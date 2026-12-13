import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
The linear map of cyclic convolution by a divisor of X^b - 1 has rank
the degree of its complementary factor. No splitting field is needed.
-/

namespace ABCHeight.Cyclic

open Module Polynomial

noncomputable section

variable {F : Type*} [Field F]

def cyclicMul (p q : F[X]) :
    (F[X] ⧸ Ideal.span {p}) →ₗ[F] (F[X] ⧸ Ideal.span {p}) :=
  LinearMap.mulLeft F (Ideal.Quotient.mk (Ideal.span {p}) q)

theorem factor_rank {p q r : F[X]} (fac : q * r = p) (hq : q ≠ 0) :
    finrank F (LinearMap.range (cyclicMul p q)) = r.natDegree := by
  let m := (Ideal.Quotient.mkₐ F (Ideal.span {p})).toLinearMap
  let h := (Ideal.Quotient.mkₐ F (Ideal.span {r})).toLinearMap
  have sm : Function.Surjective m := Ideal.Quotient.mkₐ_surjective F _
  have sh : Function.Surjective h := Ideal.Quotient.mkₐ_surjective F _
  let f := (cyclicMul p q).comp m
  have he : f.ker = h.ker := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change Ideal.Quotient.mk (Ideal.span {p}) q * Ideal.Quotient.mk _ x = 0 ↔
      Ideal.Quotient.mk (Ideal.span {r}) x = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton, Ideal.mem_span_singleton, ← fac, mul_dvd_mul_iff_left hq]
  have hr : f.range = (cyclicMul p q).range :=
    LinearMap.range_comp_of_range_eq_top (cyclicMul p q) (LinearMap.range_eq_top.mpr sm)
  rw [← hr, ← f.quotKerEquivRange.finrank_eq, he,
    (h.quotKerEquivOfSurjective sh).finrank_eq]
  exact finrank_quotient_span_eq_natDegree

#print axioms factor_rank

end

end ABCHeight.Cyclic
