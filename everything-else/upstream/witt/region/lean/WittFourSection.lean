import WittFourInverse
import Mathlib.Data.Nat.Choose.Dvd

/-! # A truncated binomial for every cost between the endpoint and the midpoint -/

noncomputable section
namespace ABCHeight.WittArc

open Finset MvPolynomial

def fourCut (p u : ℕ) := u - (p-1)/2

def fourSave (p u : ℕ) := if u = p then p else fourCut p u

def fourPoly {A : Type*} [CommRing A] (p u : ℕ) (a b c : A) :=
  c - b^(2*p-u) * ∑ j ∈ range (fourCut p u),
    (b-a^(2*p))^j * a^(2*p*(u-j)-p^2) * (u.choose j : A)

variable {p u j : ℕ} {k : Type*} [Field k]

lemma fourCut_le (p u : ℕ) : fourCut p u ≤ u := Nat.sub_le ..

lemma fourCut_degree (hj : j < fourCut p u) : p^2 ≤ 2*p*(u-j) := by
  unfold fourCut at hj
  rw [sq,mul_comm 2 p,mul_assoc]
  exact Nat.mul_le_mul_left p (by omega)

lemma fourPoly_cleared {A : Type*} [CommRing A] (hu : u ≤ p) (a b c : A) :
    a^(p^2)*fourPoly p u a b c =
      (a^(p^2)*c - b^(2*p)) + b^(2*p-u) * ∑ j ∈ range (u+1) \ range (fourCut p u),
          (b-a^(2*p))^j * (a^(2*p))^(u-j) * (u.choose j : A) := by
  let f (j : ℕ) := (b-a^(2*p))^j * (a^(2*p))^(u-j) * (u.choose j : A)
  have he : b^u = ∑ j ∈ range (u+1), f j := by
    simpa only [f,sub_add_cancel] using add_pow (b-a^(2*p)) (a^(2*p)) u
  have hh : range (fourCut p u) ⊆ range (u+1) :=
    range_mono ((fourCut_le p u).trans (Nat.le_succ _))
  have hs := sum_sdiff hh (f := f)
  rw [← he] at hs
  have ha :
      a^(p^2)*(∑ j ∈ range (fourCut p u),
        (b-a^(2*p))^j*a^(2*p*(u-j)-p^2)*(u.choose j:A)) =
      ∑ j ∈ range (fourCut p u), f j := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j hj => ?_
    unfold f
    rw [← mul_assoc,mul_left_comm (a^(p^2)),← pow_add,
      Nat.add_sub_of_le (fourCut_degree (mem_range.mp hj)),← pow_mul]
  have hv : b^(2*p) = b^(2*p-u)*b^u := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [fourPoly,mul_sub,mul_left_comm (a^(p^2)),ha,hv,← hs]
  unfold f
  ring

lemma fourPoly_map {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (a b c : A) :
    φ (fourPoly p u a b c) = fourPoly p u (φ a) (φ b) (φ c) := by
  simp only [fourPoly,map_sub,map_mul,map_pow,map_sum,map_natCast]

variable [Fact p.Prime] [CharP k p]

lemma fourPoly_presents (u : ℕ) :
    Presents p (fourPoly p u (X 0) (X 1) (X 2) : MP k)
      (fourPoly p u (oppCoord p 0) (oppCoord p 1) (oppCoord p 2)) := by
  intro U V hu hv he
  rw [fourPoly_map,fourPoly_map,oppCoord_presents p 0 U V hu hv he,
    oppCoord_presents p 1 U V hu hv he,oppCoord_presents p 2 U V hu hv he]

end ABCHeight.WittArc
