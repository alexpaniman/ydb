CREATE TABLE `/Root/DecimalDirectLeft` (
            Id Int32 NOT NULL, N Int32 NOT NULL, K Decimal(10,0), K2 Decimal(10,0), KR Decimal(10,0) NOT NULL, Marker Int32, PRIMARY KEY (Id)) WITH (Store = Column);
        CREATE TABLE `/Root/DecimalDirectRight` (
            Id Int32 NOT NULL, N Int32 NOT NULL, K Decimal(10,0), K2 Decimal(10,0), KR Decimal(10,0) NOT NULL, Marker Int32, PRIMARY KEY (Id)) WITH (Store = Column);
        CREATE TABLE `/Root/DecimalEmptyRight` (
            Id Int32 NOT NULL, N Int32 NOT NULL, K Decimal(10,0), K2 Decimal(10,0), KR Decimal(10,0) NOT NULL, Marker Int32, PRIMARY KEY (Id)) WITH (Store = Column);
CREATE TABLE `/Root/DecimalIdentityLeft` (
            KR Decimal(10,0) NOT NULL, Id Int32 NOT NULL, Marker Int32,
            PRIMARY KEY (KR, Id)) WITH (Store = Column);
        CREATE TABLE `/Root/DecimalIdentityRight` (
            Id Int32 NOT NULL, N Int32 NOT NULL, Marker Int32, PRIMARY KEY (Id)) WITH (Store = Column);
CREATE TABLE `/Root/DecimalDomainLow` (Id Int32 NOT NULL, K Decimal(10,0) NOT NULL, PRIMARY KEY(Id)) WITH (Store = Column);
                CREATE TABLE `/Root/DecimalDomainHigh` (Id Int32 NOT NULL, K Decimal(12,1) NOT NULL, PRIMARY KEY(Id)) WITH (Store = Column);
