#!/bin/sh
set -eu
python3 -B make.py
g++ -std=c++20 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all check.cpp -o check
./check weights.txt
