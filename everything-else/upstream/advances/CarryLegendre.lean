import CarryRank

/-!
The explicit Legendre polynomial in the residual kernel.
The finite sum used for the diagonal approximation is evaluated
by a one-step recurrence modulo p.
-/

namespace ABCHeight.Cauchy.Residual

open Polynomial Finset

variable {K : Type*} [Field K]

noncomputable def leg (q : ℕ) (a : K) : K[X] :=
  ∑ j ∈ range (q+1), C (((q.choose j : ℕ) : K)^2 * (a⁻¹)^j)*X^j

private noncomputable def recip (K : Type*) [Field K] (q n : ℕ) : K :=
  ∑ j ∈ range (q+1), ((q.choose j : ℕ) : K)^2 / ((n:K)-j)

private lemma recip_step {p q n : ℕ} [CharP K p] (h : p = 2*q+1)
    (hn : q < n) (hnp : n < p) :
    (n:K)^2 * recip K q n = ((q:K)-(n-1 : ℕ))^2 * recip K q (n-1) := by
  have hnz (i : ℕ) (hi : i < n) : (n:K)-i ≠ 0 := by
    rw [← Nat.cast_sub hi.le]
    intro he
    have := Nat.le_of_dvd (by omega : 0 < n-i) ((CharP.cast_eq_zero_iff K p _).mp he)
    omega
  have hq : (2:K)*q+1=0 := by
    have hp : ((2*q+1:ℕ) : K) = 0 := by rw [← h,CharP.cast_eq_zero K p]
    push_cast at hp
    exact hp
  let c := fun j : ℕ => ((q.choose j : ℕ) : K)^2
  have he (j : ℕ) (hj : j ≤ q) :
      (n:K)^2 * (c j / ((n:K)-j)) =
      ((n:K)+j)*c j + (j:K)^2*c j/((n:K)-j) := by
    have := hnz j (by omega)
    field_simp
    ring
  have hs : ∑ j ∈ range (q+1), (j:K)^2*c j/((n:K)-j) =
      ∑ j ∈ range (q+1), ((q:K)-j)^2*c j/(((n-1:ℕ):K)-j) := by
    rw [sum_range_succ',sum_range_succ (fun j => ((q:K)-j)^2*c j/(((n-1:ℕ):K)-j))]
    simp only [Nat.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,zero_mul,zero_div,sub_self,add_zero]
    refine sum_congr rfl ?_
    intro j hj
    have hjq := mem_range.mp hj
    have hc := congrArg (fun x : ℕ => (x:K)) (Nat.choose_succ_right_eq q j)
    simp only [Nat.cast_mul,Nat.cast_sub hjq.le] at hc
    unfold c
    rw [mul_comm _ (((q.choose (j+1) : ℕ) : K)^2),← mul_pow,hc,mul_pow,
      Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_add,Nat.cast_one]
    ring
  have ht (j : ℕ) (hj : j ≤ q) :
      ((n:K)+j)*c j + ((q:K)-j)^2*c j/(((n-1:ℕ):K)-j) =
        ((q:K)-(n-1:ℕ))^2 * (c j/(((n-1:ℕ):K)-j)) := by
    by_cases hz : n-1=j
    · have hnj : n=q+1 := by omega
      have hjq : j=q := by omega
      rw [hz,sub_self,div_zero,div_zero,mul_zero,add_zero,hnj,hjq,Nat.cast_add,Nat.cast_one]
      rw [show (q:K)+1+q = 0 by linear_combination hq,zero_mul]
    · have hz' : (((n-1:ℕ):K)-j) ≠ 0 := by
        rw [← Nat.cast_sub (by omega : j ≤ n-1)]
        intro he'
        have := Nat.le_of_dvd (by omega : 0 < n-1-j)
          ((CharP.cast_eq_zero_iff K p _).mp he')
        omega
      field_simp
      rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
      linear_combination ((n:K)-1-j)*c j*hq
  unfold recip
  rw [mul_sum,mul_sum]
  change ∑ j ∈ range (q+1), (n:K)^2 * (c j / ((n:K)-j)) = _
  rw [sum_congr rfl (fun j hj => he j (by have := mem_range.mp hj;omega)),
    sum_add_distrib,hs,← sum_add_distrib]
  exact sum_congr rfl (fun j hj => ht j (by have := mem_range.mp hj;omega))


private lemma recip_zero {p q n : ℕ} [CharP K p] (h : p = 2*q+1)
    (hn : q < n) (hnp : n < p) : recip K q n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn0 : (n:K) ≠ 0 := by
      intro he
      have := Nat.le_of_dvd (by omega : 0 < n) ((CharP.cast_eq_zero_iff K p _).mp he)
      omega
    apply (mul_left_cancel₀ (pow_ne_zero 2 hn0))
    rw [recip_step h hn hnp,mul_zero]
    by_cases hz : n-1=q
    · simp [hz]
    · rw [ih (n-1) (by omega) (by omega) (by omega),mul_zero]

lemma leg_bound (q : ℕ) (a : K) : (leg q a).natDegree ≤ q := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply natDegree_mul_le.trans
  rw [natDegree_C,natDegree_X_pow]
  have := mem_range.mp hi
  omega

lemma leg_nonzero (q : ℕ) (a : K) : leg q a ≠ 0 := by
  intro he
  have hc := congrArg (fun h : K[X] => h.coeff 0) he
  simp only [leg,finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero] at hc
  rw [sum_eq_single 0] at hc
  · simp at hc
  · intro j _ hj
    exact ite_eq_right (Ne.symm hj)
  · simp

lemma coeff_carry {n p : ℕ} (a b : K) (hn : 0 < n) (hnp : n < p) :
    (carry p a b).coeff n = (a⁻¹)^(n-1) / (n:K) := by
  unfold carry
  rw [coeff_add,coeff_C,ite_eq_right (by omega : n ≠ 0),zero_add,finsetSum_coeff,
    sum_eq_single (n-1)]
  · rw [coeff_C_mul_X_pow,show n-1+1=n by omega,ite_eq_left rfl]
  · intro j _ hj
    rw [coeff_C_mul_X_pow,ite_eq_right (by omega : n ≠ j+1)]
  · intro he
    rw [mem_range] at he
    omega

lemma leg_coeff {p q n : ℕ} [CharP K p] (h : p = 2*q+1) (a b : K)
    (hn : q < n) (hnp : n < p) : (carry p a b * leg q a).coeff n = 0 := by
  have hr := recip_zero (K:=K) h hn hnp
  have hu : (carry p a b * leg q a).coeff n = (a⁻¹)^(n-1)*recip K q n := by
    unfold leg recip
    rw [mul_sum,finsetSum_coeff,mul_sum]
    refine sum_congr rfl ?_
    intro j hj
    have := mem_range.mp hj
    rw [← mul_assoc,coeff_mul_X_pow',ite_eq_left (by omega : j ≤ n),mul_comm _ (C _),
      coeff_C_mul,coeff_carry a b (by omega) (by omega),Nat.cast_sub (by omega : j ≤ n)]
    rw [show (a⁻¹)^(n-1) = (a⁻¹)^j * (a⁻¹)^(n-j-1) by
      rw [←pow_add,show j+(n-j-1) = n-1 by omega]]
    ring
  rw [hu,hr,mul_zero]


lemma carry_leg_low {p q : ℕ} [CharP K p] (h : p = 2*q+1) (a b : K) :
    (low p (carry p a b) (leg q a)).natDegree ≤ q := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_cases hn' : n < p
  · have he := leg_coeff h a b hn hn'
    rw [← split p (carry p a b) (leg q a),coeff_add,coeff_X_pow_mul',
      ite_eq_right (not_le_of_gt hn'),add_zero] at he
    exact he
  · exact coeff_eq_zero_of_natDegree_lt
      ((low_bound (by omega : 0 < p) _ _).trans_le (by omega))

lemma carry_leg_high {p q : ℕ} (h : p = 2*q+1) (a b : K) :
    (high p (carry p a b) (leg q a)).natDegree ≤ q := by
  unfold high
  rw [natDegree_divByMonic _ (monic_X_pow _),natDegree_X_pow]
  have h₁ := carry_bound p (by omega) a b
  have h₂ := leg_bound q a
  have h₃ : (carry p a b * leg q a).natDegree ≤
    (carry p a b).natDegree+(leg q a).natDegree := natDegree_mul_le
  omega

lemma multiply_blocks {p q : ℕ} (hp : p = 2*q+1) (f g h : K[X])
    (hl : (low p f g).natDegree ≤ q) (hh : h.natDegree ≤ q) :
    low p f (g*h) = low p f g * h ∧ high p f (g*h) = high p f g * h := by
  have hb : (low p f g*h).natDegree < p := by
    exact natDegree_mul_le.trans_lt (by omega)
  apply eq_blocks (low_bound (by omega) _ _) hb
  rw [split,← mul_assoc,← split p f g,add_mul,mul_assoc]

lemma leg_kernel_low {p q : ℕ} [CharP K p] (hp : p = 2*q+1) (a b u v : K) :
    low p (carry p a u) (high p (carry p b v) (leg q a * leg q b)) =
    high p (carry p b v) (low p (carry p a u) (leg q a * leg q b)) := by
  let f := carry p a u
  let g := carry p b v
  let Q := leg q a
  let R := leg q b
  have hf := carry_leg_low hp a u
  have hg := carry_leg_low hp b v
  have hu := carry_leg_high hp b v
  have h₁ := multiply_blocks hp f Q R hf (leg_bound q b)
  have h₂ := multiply_blocks hp g R Q hg (leg_bound q a)
  have h₃ := multiply_blocks hp f Q (high p g R) hf hu
  have h₄ := multiply_blocks hp g R (low p f Q) hg hf
  change low p f (high p g (Q*R)) = high p g (low p f (Q*R))
  rw [h₁.1,mul_comm Q R,h₂.2,mul_comm (high p g R) Q,h₃.1,
     mul_comm (low p f Q) R,h₄.2,mul_comm]

/-- At every pair of residual parameters, the product of the
two scaled Legendre polynomials is killed by the commutator. -/
theorem leg_kernel {p q : ℕ} [CharP K p] (hp : p = 2*q+1) (a b z w u v : K) :
    let h := leg q a * leg q b
    h ≠ 0 ∧ h.natDegree < p ∧
    act p z (carry p a u) (act p w (carry p b v) h) =
      act p w (carry p b v) (act p z (carry p a u) h) := by
  intro h
  have hp0 : 0 < p := by omega
  refine ⟨mul_ne_zero (leg_nonzero _ _) (leg_nonzero _ _),?_,?_⟩
  · have hs := leg_bound q a
    have ht := leg_bound q b
    exact natDegree_mul_le.trans_lt (by omega)
  · apply sub_eq_zero.mp
    rw [act_comm p hp0 z w _ _ h (carry_bound p hp0 _ _) (carry_bound p hp0 _ _),
      show h = leg q a * leg q b from rfl,leg_kernel_low hp,sub_self,mul_zero]


/-- Exact rank and explicit kernel for the common-basis commutator
of the two genuine residue actions. -/
theorem carry_kernel_exact {p q : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hq : p = 2*q+1)
    {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) (hab : b ≠ a) (u v : ZMod p) :
    let L := pairAct p (by omega) a b a b u v
    Module.finrank (ZMod p) (LinearMap.range L) = p-1 ∧
    ∀ h : degreeLT (ZMod p) p,
      h ∈ LinearMap.ker L ↔ ∃ z : ZMod p, z • (leg q a * leg q b) = h.val := by
  intro L
  obtain ⟨hk,hr⟩ := comm_rank hp ha hb hab u v
  obtain ⟨hn,hd,he⟩ := leg_kernel hq a b a b u v
  let G : degreeLT (ZMod p) p := ⟨leg q a * leg q b,mem_degreeLT.mpr
    ((natDegree_lt_iff_degree_lt hn).mp hd)⟩
  have hnG : G ≠ 0 := fun h => hn (congrArg Subtype.val h)
  have heG : G ∈ LinearMap.ker L := by
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    exact sub_eq_zero.mpr he
  have hs : Submodule.span (ZMod p) {G} = LinearMap.ker L := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact heG
    · have hG := finrank_span_singleton (K := ZMod p) hnG
      exact hk.le.trans hG.ge
  refine ⟨hr,?_⟩
  intro h
  rw [← hs, Submodule.mem_span_singleton]
  exact ⟨fun ⟨z,hz⟩ => ⟨z, congrArg Subtype.val hz⟩,
         fun ⟨z,hz⟩ => ⟨z, Subtype.ext hz⟩⟩

end ABCHeight.Cauchy.Residual

#print axioms ABCHeight.Cauchy.Residual.carry_kernel_exact
