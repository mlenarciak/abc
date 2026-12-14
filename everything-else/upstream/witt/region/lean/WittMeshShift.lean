import WittMeshPrecision

/-! # Exact adjacent positions of the split -/

noncomputable section
namespace ABCHeight.WittArc.Mesh
open WittVector Finset
variable {p a b j : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]

def seam (a b : ℕ) (T : WittVector p k) : WittVector p k :=
  -((-T)^a) * (T-head b T) * p^a

def low (a b : ℕ) (T : WittVector p k) : WittVector p k :=
  match a with
  | 0 => init b (-T)
  | i+1 => right i b T

omit [CharP k p] in
lemma previous (a b : ℕ) (T : WittVector p k) :
    right a b T - low a b T = seam a b T := by
  cases a with
  | zero =>
    simp only [right,low,seam,partialSum,range_zero,sum_empty,head,pow_zero]
    ring
  | succ a =>
    simp only [right,low,seam,partialSum,sum_range_succ,pow_succ (p : WittVector p k)]
    ring

lemma next (Z T : WittVector p k)
    (he : Z+T+(p : WittVector p k)*Z*T = 0) (a b : ℕ) :
    left b Z - right a b T = seam a b T * Z * p := by
  rw [left,right,init_prefix Z T he b,seam]
  have hZ := prefix_remainder Z T he a
  linear_combination he - ((p : WittVector p k)*(T-head b T))*hZ

lemma mul_lead (W A : WittVector p k) (j : ℕ)
    (h : ∀ i < j, W.coeff i = 0) :
    (W*A).coeff j = W.coeff j * A.coeff 0 ^ (p^j) := by
  induction j generalizing W A with
  | zero => rw [mul_coeff_zero,pow_zero,pow_one]
  | succ j ih =>
    have he := V_drop W (h 0 (Nat.succ_pos _))
    calc
      (W*A).coeff (j+1) = (verschiebung (drop W) * A).coeff (j+1) := by rw [he]
      _ = (drop W * WittVector.frobenius A).coeff j := by
        rw [← verschiebung_mul_frobenius,verschiebung_coeff_add_one]
      _ = _ := by
        rw [ih (drop W) (WittVector.frobenius A) (fun i hi => h (i+1) (Nat.succ_lt_succ hi)),coeff_frobenius_charP,
          drop_coeff,← pow_mul,pow_succ']

lemma sewn (Z T : WittVector p k)
    (he : Z+T+(p : WittVector p k)*Z*T = 0) (a b : ℕ) :
    (left b Z).coeff (a+b+1) - (right a b T).coeff (a+b+1) =
      ((right a b T).coeff (a+b) - (low a b T).coeff (a+b))^p *
      Z.coeff 0^(p^(a+b+1)) := by
  have H : ∀ j < a+b, (seam a b T).coeff j = 0 := by
    rw [add_comm]
    exact low_vanish T _ a b
  have G : ∀ j < a+b+1, (left b Z-right a b T).coeff j = 0 := by
    rw [next Z T he a b]
    have hu : truncate (a+b) (seam a b T) = 0 := by
      apply TruncatedWittVector.ext
      intro i
      rw [coeff_truncate,TruncatedWittVector.coeff_zero]
      exact H _ i.isLt
    rintro (_|j) hj
    · exact mul_charP_coeff_zero _
    rw [mul_charP_coeff_succ]
    have ht : truncate (a+b) (seam a b T * Z) = 0 := by rw [map_mul,hu,zero_mul]
    have hr := congrArg (fun U : TruncatedWittVector p (a+b) k =>
      U.coeff ⟨j,Nat.lt_of_succ_lt_succ hj⟩) ht
    rw [coeff_truncate,TruncatedWittVector.coeff_zero] at hr
    rw [hr,zero_pow (Fact.out : p.Prime).ne_zero]
  have H' : ∀ j < a+b, (right a b T-low a b T).coeff j = 0 := by
    rw [previous]
    exact H
  rw [← sub_coeff_eq _ _ _ (low_eq_of_sub_zero _ _ _ G),
      ← sub_coeff_eq _ _ _ (low_eq_of_sub_zero _ _ _ H'),previous,next Z T he,
      mul_charP_coeff_succ,mul_lead _ _ _ H,mul_pow,← pow_mul,pow_succ]

end ABCHeight.WittArc.Mesh
