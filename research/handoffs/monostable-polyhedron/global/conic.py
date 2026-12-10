"""Numerical search for nonnegative combinations of exact symmetric matrices."""

import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/".desk"/"research-packages"))
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import clarabel as cb
import numpy as np
from scipy import sparse


def triangle(matrix):
    n = len(matrix)
    j, i = np.tril_indices(n)
    return matrix[i, j] * np.where(i == j, 1., 2.**.5)


def combine(matrices):
    """Maximize t with sum(w)=1, w>=0 and sum(w_i B_i)-tI PSD."""
    m, n = len(matrices), len(matrices[0])
    psd = np.column_stack([*[-triangle(np.asarray(b, dtype=float)) for b in matrices],
                           triangle(np.eye(n))])
    total = sparse.csc_matrix(np.r_[np.ones(m),0.][None,:])
    sign = sparse.hstack((-sparse.eye(m), sparse.csc_matrix((m,1))), format="csc")
    a = sparse.vstack((total,sign,sparse.csc_matrix(psd)), format="csc")
    cones = [cb.ZeroConeT(1), cb.NonnegativeConeT(m), cb.PSDTriangleConeT(n)]
    rhs = np.r_[1., np.zeros(m+psd.shape[0])]
    opt = cb.DefaultSettings()
    opt.verbose = False
    opt.max_iter = 125
    opt.max_threads = 1
    opt.tol_gap_abs = opt.tol_gap_rel = opt.tol_feas = 1.e-8
    s = cb.DefaultSolver(sparse.csc_matrix((m+1,m+1)),np.r_[np.zeros(m),-1.],a,rhs,cones,opt).solve()
    if s.x is None:
        return -np.inf, np.zeros(m)
    return s.x[-1], np.maximum(np.asarray(s.x[:-1]), 0.)
