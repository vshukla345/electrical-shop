# Same recipe as the other apps: start from Python, install libraries, copy the app, run it.
FROM python:3.12-slim
WORKDIR /app

COPY requirements.txt .
RUN pip install --no-cache-dir -r requirements.txt

COPY app.py .
COPY seed_items.json .
COPY sample-data ./sample-data
COPY static ./static

# Stock, bills and customers live in /data. On Render attach a persistent disk at /data -
# without one, EVERYTHING is wiped on each restart or deploy.
ENV ELEC_DB=/data/electrical.db
RUN mkdir -p /data

EXPOSE 8000
# Secrets (ELEC_OWNER_PASSWORD) are set as environment variables on the host, never written here.
CMD ["sh", "-c", "uvicorn app:app --host 0.0.0.0 --port ${PORT:-8000}"]
