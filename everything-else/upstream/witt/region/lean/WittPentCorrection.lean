import WittPentFine

/-! # The common binomial correction for the first and middle intervals -/

noncomputable section
namespace ABCHeight.WittArc.Pent

open Finset
variable {p u v : ℕ} {A : Type*} [CommRing A]

def correction (p u : ℕ) (Y Q L H J : A) :=
  H * (∑ j ∈ range (cut p u),
    L^j*Y^(u-j)*Q^(3*(u-j)-p)*(u.choose j : A)) +
    L^(cut p u)*Y^(u-cut p u)*J*(u.choose (cut p u) : A)

def fullTerm (u : ℕ) (Y Q L : A) (j : ℕ) :=
  L^j*Y^(u-j)*Q^(3*(u-j))*(u.choose j : A)

lemma correction_map {B : Type*} [CommRing B]
    (ϕ : A →+* B) (p u : ℕ) (Y Q L H J : A) :
    ϕ (correction p u Y Q L H J) =
      correction p u (ϕ Y) (ϕ Q) (ϕ L) (ϕ H) (ϕ J) := by
  simp only [correction,map_mul,map_add,map_sum,map_pow,map_natCast]

lemma correction_cleared (p u : ℕ) (Y Q L H J : A) :
    H*(L+Y*Q^3)^u-Q^p*correction p u Y Q L H J =
      L^(cut p u)*Y^(u-cut p u)*(Q^(3*(u-cut p u))*H-Q^p*J)*(u.choose (cut p u):A)
        + H * ∑ j ∈ range (u+1) \ range (cut p u+1), fullTerm u Y Q L j := by
  let f := fullTerm u Y Q L
  have he : (L+Y*Q^3)^u = ∑ j ∈ range (u+1), f j := by
    rw [add_pow]
    apply sum_congr rfl
    intro j _
    rw [mul_pow,← pow_mul,← mul_assoc]
    rfl
  have hu : cut p u ≤ u := Nat.sub_le ..
  have hs := sum_sdiff (range_mono (Nat.succ_le_succ hu)) (f := f)
  rw [← he,sum_range_succ] at hs
  have ht : Q^p*(∑ j ∈ range (cut p u),
      L^j*Y^(u-j)*Q^(3*(u-j)-p)*(u.choose j : A)) = ∑ j ∈ range (cut p u), f j := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [← mul_assoc,mul_left_comm (Q^p),← pow_add,
      Nat.add_sub_of_le (digit_cost (mem_range.mp hj))]
    rfl
  rw [← hs,correction,mul_add (Q^p),mul_left_comm (Q^p) H,ht]
  unfold f fullTerm
  ring

end ABCHeight.WittArc.Pent
