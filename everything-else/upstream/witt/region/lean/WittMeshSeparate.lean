import WittMeshChange

/-! # A mixed power split without any division by binomial coefficients -/

noncomputable section
namespace ABCHeight.WittArc.Mesh
open WittVector Finset
variable {k : Type*} [Field k] {p b L i j d : ℕ} [Fact p.Prime] [CharP k p] [Infinite k]

def Separate (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] (L d i j : ℕ) : Prop :=
  ∃ U V : WittVector p (MP k), Small L i U ∧ Small L j V ∧
    ∀ Z T : WittVector p k, Z + T + p*Z*T = 0 →
      truncate L (readAt U Z.coeff - readAt V T.coeff) =
        truncate L (Z^i*(-T)^j * (p : WittVector p k)^d)

lemma left_zero (d j : ℕ) : Separate k p L d 0 j := by
  let T := point p L k
  have ht : Small L 1 T := point_small
  have hx : Small L j (-( (-T)^j * (p : WittVector p (MP k))^d)) := by
    simpa only [one_mul,zero_mul,add_zero] using
      ((ht.neg.pow j).mul ((Small.nat p).pow d)).neg
  refine ⟨0,_,?_,hx,?_⟩
  · simpa using (Small.nat (L := L) (p := p) (k := k) 0)
  intro U V he
  simp only [readAt,T,map_zero,map_neg,map_mul,map_pow,map_natCast,read_point,
    pow_zero,one_mul,zero_sub,neg_neg,truncate_init]

lemma right_zero (d i : ℕ) : Separate k p L d i 0 := by
  let Z := point p L k
  have hz : Small L 1 Z := point_small
  have hx : Small L i (Z^i * (p : WittVector p (MP k))^d) := by
    simpa only [one_mul,zero_mul,add_zero] using
      (hz.pow i).mul ((Small.nat p).pow d)
  refine ⟨_,0,hx,?_,?_⟩
  · simpa using (Small.nat (L := L) (p := p) (k := k) 0)
  intro U V he
  simp only [readAt,Z,map_zero,map_mul,map_pow,map_natCast,read_point,
    pow_zero,mul_one,sub_zero,truncate_init]

omit [CharP k p] [Infinite k] in
lemma mixed_step (Z T : WittVector p k) (he : Z+T+p*Z*T=0) (i j d : ℕ) :
    Z^(i+1)*(-T)^j*p^d - Z^i*(-T)^(j+1)*p^d =
      Z^(i+1)*(-T)^(j+1)*p^(d+1) := by
  rw [pow_succ Z,pow_succ (-T),pow_succ (p : WittVector p k)]
  linear_combination (Z^i*(-T)^j*p^d)*he

lemma separate (hd : i+j ≤ d+1) : Separate k p L d i j := by
  induction d generalizing i j with
  | zero =>
    rcases (show i = 0 ∨ j = 0 by omega) with rfl|rfl
    · exact left_zero _ _
    · exact right_zero _ _
  | succ d ih =>
    cases i with
    | zero => exact left_zero _ _
    | succ i =>
      cases j with
      | zero => exact right_zero _ _
      | succ j =>
        obtain ⟨A,B,hA,hB,hAB⟩ := ih (i := i+1) (j := j) (by omega)
        obtain ⟨C,D,hC,hD,hCD⟩ := ih (i := i) (j := j+1) (by omega)
        refine ⟨_,_,hA.sub (hC.mono (Nat.le_succ i)),(hB.mono (Nat.le_succ j)).sub hD,?_⟩
        intro Z T he
        have hs (W X : WittVector p (MP k)) (v : ℕ → k) :
            readAt (W-X) v = readAt W v - readAt X v := map_sub _ _ _
        rw [hs,hs,sub_sub_sub_comm,← mixed_step Z T he i j d,map_sub,hAB Z T he,hCD Z T he,
          map_sub]

end ABCHeight.WittArc.Mesh
