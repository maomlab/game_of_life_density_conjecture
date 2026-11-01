"""Simulate DFS node counts with and without branch-and-bound (sum of subtree maxima <= c)."""
import sys, re, pickle
sys.setrecursionlimit(100000)
from certlib import *

def tmax(t, cache={}):
    k = id(t)
    if k in cache: return cache[k][1]
    v = t[1] if t[0] == 'leaf' else max(tmax(t[1]), tmax(t[2]))
    cache[k] = (t, v)
    return v

def step(state, k, v):
    sc, t = state
    if sc and sc[0] == k:
        if t[0] == 'node':
            t = t[2] if v else t[1]
        return (sc[1:], t)
    return state

def count(fs, k, n, c, prune):
    if prune and sum(tmax(t) for _, t in fs) <= c:
        return 1, 0
    if k == n:
        tot = sum(tree_eval(t, []) for _, t in fs)
        assert tot <= c, tot
        return 1, 1
    a0, l0 = count([step(s, k, 0) for s in fs], k + 1, n, c, prune)
    a1, l1 = count([step(s, k, 1) for s in fs], k + 1, n, c, prune)
    return a0 + a1 + 1, l0 + l1

if __name__ == "__main__":
    d = pickle.load(open(sys.argv[1], "rb"))
    fs, n, c = d['fs'], d['n'], d['c']
    print("plain:", count(fs, 0, n, c, False))
    print("bnb:  ", count(fs, 0, n, c, True))
