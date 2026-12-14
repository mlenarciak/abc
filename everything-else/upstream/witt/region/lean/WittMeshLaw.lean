import WittAttainment

/-!
# An exact split of inverse Witt coordinates at every position

The opposite side retains the ordinary geometric sum, while the
first side retains only the prefix of the opposite vector. The
discarded terms are a product with at least h+1 vanishing entries.
-/

noncomputable section
namespace ABCHeight.WittArc.Mesh
open WittVector Finset
variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k]

def partialSum (b : ℕ) (Z : WittVector p k) : WittVector p k :=
  ∑ j ∈ range b, (p : WittVector p k)^j * (-Z)^(j+1)

/-- Take the first b entries in the chart with opposite sign.
This avoids a negation carry in characteristic two. -/
def head (b : ℕ) (Z : WittVector p k) : WittVector p k :=
  -init b (-Z)

def left (b : ℕ) (Z : WittVector p k) : WittVector p k :=
  Z + p * Z * head b (partialSum b Z)

def right (a b : ℕ) (T : WittVector p k) : WittVector p k :=
  -T - p * partialSum a T * (T - head b T)

lemma prefix_remainder (Z T : WittVector p k)
    (he : Z + T + (p : WittVector p k)*Z*T = 0) (n : ℕ) :
    Z = partialSum n T + (p : WittVector p k)^n * (-T)^n * Z := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    unfold partialSum at ih ⊢
    conv_lhs => rw [ih]
    rw [sum_range_succ, pow_succ (p : WittVector p k), pow_succ (-T)]
    linear_combination (p : WittVector p k)^n * (-T)^n * he

omit [Fact p.Prime] in
lemma coeff_init (b : ℕ) (Z : WittVector p k) (j : ℕ) :
    (init b Z).coeff j = if j < b then Z.coeff j else 0 := by
  simp only [init,select,coeff_mk]
  split_ifs <;> rfl

variable [CharP k p]

lemma init_prefix (Z T : WittVector p k)
    (he : Z+T+(p : WittVector p k)*Z*T = 0) (b : ℕ) :
    head b (partialSum b Z) = head b T := by
  have he' : T+Z+(p : WittVector p k)*T*Z = 0 := by
    linear_combination he
  have H := congrArg (truncate b) (prefix_remainder T Z he' b)
  have h0 : truncate b ((p : WittVector p k)^b) = 0 := by
    apply TruncatedWittVector.ext
    intro i
    rw [coeff_truncate,TruncatedWittVector.coeff_zero]
    simpa only [one_mul] using mul_pow_charP_coeff_zero (1 : WittVector p k) i.isLt
  rw [map_add,map_mul,map_mul,h0,zero_mul,zero_mul,add_zero] at H
  rw [head,head]
  congr 1
  have H := congrArg Neg.neg H
  rw [← map_neg,← map_neg] at H
  ext1 j
  rw [coeff_init,coeff_init]
  split
  · exact congrArg (fun U : TruncatedWittVector p b k => U.coeff ⟨j,by assumption⟩) H.symm
  · rfl

lemma low_vanish (T L : WittVector p k) (a b : ℕ) :
    ∀ j < b+a, (L * (T-head b T) * p^a).coeff j = 0 := by
  have h0 : truncate b (T-head b T) = 0 := by
    have H : truncate b (init b (-T)) = truncate b (-T) := by
      apply TruncatedWittVector.ext
      intro i
      rw [coeff_truncate,coeff_truncate,coeff_init,ite_eq_left i.isLt]
    rw [head,map_sub,map_neg,H,map_neg,neg_neg,sub_self]
  have h1 : truncate b (L * (T-head b T)) = 0 := by
    rw [map_mul,h0,mul_zero]
  intro j hj
  by_cases hu : j < a
  · exact mul_pow_charP_coeff_zero _ hu
  obtain ⟨u,hu'⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hu)
  have he : (L*(T-head b T)).coeff u = 0 := by
    have hh := congrArg (fun U : TruncatedWittVector p b k => U.coeff ⟨u,by omega⟩) h1
    rw [coeff_truncate,TruncatedWittVector.coeff_zero] at hh
    exact hh
  rw [hu',add_comm a u,mul_pow_charP_coeff_succ,he,zero_pow (pow_pos (Fact.out : p.Prime).pos _).ne']

lemma split_coeff (Z T : WittVector p k)
    (he : Z+T+(p : WittVector p k)*Z*T = 0) (a b : ℕ) :
    (left b Z).coeff (a+b) = (right a b T).coeff (a+b) := by
  have hc : left b Z - right a b T =
      (-((-T)^a*Z)) * (T-head b T) * p^(a+1) := by
    rw [left,right,init_prefix Z T he b,pow_succ]
    have hZ := prefix_remainder Z T he a
    linear_combination he - ((p : WittVector p k)*(T-head b T))*hZ
  apply low_eq_of_sub_zero _ _ (b+(a+1)) _ (a+b) (by omega)
  rw [hc]
  exact low_vanish T _ (a+1) b

end ABCHeight.WittArc.Mesh
