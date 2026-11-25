#!/bin/bash
# Build the container images.  Run from the repository root.
#   hpc/build_images.sh apptainer [compute|lean|all]   on a machine with Apptainer (cluster login node)
#   hpc/build_images.sh docker                         on a machine with Docker; then convert on the cluster:
#        apptainer build gol-density_0.5.0.sif docker-archive://gol-density_0.5.0.tar
set -euo pipefail
cd "$(dirname "$0")/.."
VERSION=0.5.0
git rev-parse HEAD > hpc/container/COMMIT
mode=${1:-apptainer}; what=${2:-all}
case "$mode" in
  apptainer)
    cmd=$(command -v apptainer || command -v singularity)
    if [ "$what" = compute ] || [ "$what" = all ]; then
      "$cmd" build --fakeroot "gol-density_${VERSION}.sif" hpc/container/gol-density.def
    fi
    if [ "$what" = lean ] || [ "$what" = all ]; then
      "$cmd" build --fakeroot "gol-lean_4.35.0.sif" hpc/container/lean.def
    fi ;;
  docker)
    docker build --platform linux/amd64 -f hpc/container/Dockerfile -t "gol-density:${VERSION}" .
    docker save "gol-density:${VERSION}" -o "gol-density_${VERSION}.tar"
    echo "copy gol-density_${VERSION}.tar to the cluster and run:"
    echo "  apptainer build gol-density_${VERSION}.sif docker-archive://gol-density_${VERSION}.tar" ;;
  *) echo "usage: $0 apptainer [compute|lean|all] | docker"; exit 1 ;;
esac
