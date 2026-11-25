# Compute image for gol-density work units (LPs on CPU/GPU, C closure tools).
#
#   hpc/build_images.sh docker        (or by hand, from the repository root:)
#   git rev-parse HEAD > hpc/container/COMMIT
#   docker build -f hpc/container/Dockerfile -t gol-density:0.5.0 .
#   docker save gol-density:0.5.0 -o gol-density_0.5.0.tar                 (then copy to the cluster)
#   apptainer build gol-density_0.5.0.sif docker-archive://gol-density_0.5.0.tar
#
# The base image carries PyTorch with CUDA 12.4, which supports the Hopper GPUs (H100/H200).
# Change BASE for a different CUDA stack; the package itself only needs torch >= 2.2.
ARG BASE=pytorch/pytorch:2.5.1-cuda12.4-cudnn9-runtime
FROM ${BASE}

ENV DEBIAN_FRONTEND=noninteractive PIP_NO_CACHE_DIR=1 PYTHONUNBUFFERED=1
RUN apt-get update && apt-get install -y --no-install-recommends build-essential git make ca-certificates \
    && rm -rf /var/lib/apt/lists/*

WORKDIR /opt/gol-density
COPY pyproject.toml README.md ./
COPY src ./src
COPY csrc ./csrc
COPY tests ./tests
COPY hpc/units ./hpc/units
COPY hpc/container/COMMIT ./COMMIT

# numba speeds up the exact Bellman-Ford; python-sat is used by the SAT probes
RUN pip install numba python-sat pytest && pip install . \
    && make -C csrc && cp csrc/bin/* /usr/local/bin/

ENV GOL_DENSITY_IMAGE=gol-density:0.5.0 GOL_DENSITY_BIN=/usr/local/bin

# A build-time self-test that needs no GPU: the fast test suite (about 15 s)
# RUN python -m pytest -q -m "not slow" -p no:cacheprovider tests

ENTRYPOINT ["gol-density"]
CMD ["info"]
