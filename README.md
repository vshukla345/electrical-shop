# Electrical Shop – demo data

## First-run sample data

A brand-new, empty database is automatically populated on application startup with the fictional records in:

- `sample-data/sample-items.csv` – 15 sample products, including sample buying/selling prices and opening stock.
- `sample-data/sample-customers.csv` – 15 fictional customers, including sample opening balances.

The loader uses the same CSV validation and data models as the Owner import feature. It runs inside a SQLite write transaction and records a completion marker, so normal restarts do not add duplicates.

**Safety:** sample data is loaded only when the database has no items, customers, bills, payments, stock movements, suppliers, purchases, supplier payments, credit notes, or quotations. Existing shop databases are left untouched. The sample customers, balances, prices and stock quantities are fictional and must be reviewed or deleted before using this as a live shop.

## Disable automatic demo data

Set this environment variable before starting the app:

```bash
ELEC_DEMO_DATA=0
```

The default is enabled for a fresh demo installation. This setting only controls automatic first-run seeding; it does not remove records already loaded.

## Deployment note

Commit/merge this branch and deploy the updated application code together with the `sample-data/` directory. The sample data appears in the application database at startup; merely storing CSV files in Git does not import them. No hosted or production database is changed by this repository commit.
