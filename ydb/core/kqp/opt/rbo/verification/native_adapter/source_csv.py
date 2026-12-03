"""Read complete raw UTF-8 table exports and bind the measurements to their bytes."""

import csv
import hashlib
import io
import os
from contextlib import contextmanager
from pathlib import Path
from threading import Lock

from rbo_verifier.bounds import base_table_resolver


_FIELD_LIMIT_LOCK = Lock()


def source_paths(files, catalog, required, option):
    resolve = base_table_resolver(catalog)
    paths = {}
    for name, file_name in files:
        table = resolve(name, option).name
        paths.setdefault(table, []).append(Path(file_name))
    if not required <= paths.keys():
        raise ValueError("provide complete source files for every table with an input requirement")
    return paths


def source_integer(raw, column, limits):
    if raw in ("", "\\N") and column.nullable:
        return None
    digits = raw[1:] if raw.startswith(("-", "+")) else raw
    if not (digits.isascii() and digits.isdecimal()):
        raise ValueError(f"{column.name}: expected a decimal {column.type} or a nullable integer marker")
    value = int(raw)
    if not limits[0] <= value < limits[1]:
        raise ValueError(f"{column.name}: integer outside {column.type}")
    return value


class _HashedInput(io.FileIO):
    """Hash the original bytes as the buffered CSV reader consumes the file."""

    def __init__(self, path):
        super().__init__(path, "rb")
        self.digest = hashlib.sha256()

    def readinto(self, buffer):
        size = super().readinto(buffer)
        self.digest.update(memoryview(buffer)[:size])
        return size


@contextmanager
def source_records(path, delimiter):
    if len(delimiter) != 1 or delimiter in {'"', '\r', '\n', '\0'}:
        raise ValueError("the CSV delimiter must be one character distinct from the quote and record delimiters")
    with (_FIELD_LIMIT_LOCK, _HashedInput(path) as raw,
          io.TextIOWrapper(io.BufferedReader(raw), encoding="utf-8", newline="") as stream):
        size = os.fstat(stream.fileno()).st_size
        # The csv parser limit is process-wide. No field in a raw shard
        # contains more characters than the file contains bytes.
        original = csv.field_size_limit()
        reader = csv.reader(stream, delimiter=delimiter, strict=True)
        try:
            csv.field_size_limit(max(original, size))
            header = next(reader, [])
            if not header or len(set(header)) != len(header):
                raise ValueError(f"{path}: expected a CSV header with unique column names")

            def records():
                for row in reader:
                    if len(row) != len(header):
                        raise ValueError(f"{path}:{reader.line_num}: unexpected number of CSV fields")
                    yield row

            yield {name: i for i, name in enumerate(header)}, records(), raw.digest, size
        except csv.Error as error:
            raise ValueError(f"{path}:{reader.line_num}: {error}") from error
        finally:
            csv.field_size_limit(original)
