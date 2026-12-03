"""Read complete raw UTF-8 table exports and bind the measurements to their bytes."""

import csv
import hashlib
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


@contextmanager
def source_records(path, delimiter):
    if len(delimiter) != 1 or delimiter in {'"', '\r', '\n', '\0'}:
        raise ValueError("the CSV delimiter must be one character distinct from the quote and record delimiters")
    with path.open(encoding="utf-8", newline="") as stream, _FIELD_LIMIT_LOCK:
        size = os.fstat(stream.fileno()).st_size
        # The csv parser limit is process-wide. No field in a raw shard
        # contains more characters than the file contains bytes.
        original = csv.field_size_limit()
        digest = hashlib.sha256()

        def lines():
            for line in stream:
                digest.update(line.encode("utf-8"))
                yield line

        reader = csv.reader(lines(), delimiter=delimiter, strict=True)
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

            yield {name: i for i, name in enumerate(header)}, records(), digest, size
        except csv.Error as error:
            raise ValueError(f"{path}:{reader.line_num}: {error}") from error
        finally:
            csv.field_size_limit(original)
