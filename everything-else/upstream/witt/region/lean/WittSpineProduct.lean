import WittSpineAtom

/-! # Tiled products of simultaneous scalar differences -/

noncomputable section
namespace ABCHeight.WittArc.Spine

open Mesh Finset MvPolynomial
variable {k : Type*} [Field k] {p d H s n m u v t c : ℕ}
    [Fact p.Prime] [CharP k p] [Infinite k]

lemma partition (hs : 0 < s) (hd : s ≤ d+1) (hH : d+1 ≤ H) :
    ∃ L R : ℕ → MP k,
      (∀ i < s, Box H p ((i+1)*p^d) (L i) ∧ Box H p ((s-i)*p^d) (R i) ∧
        ∀ Z T : WittVector p k, Z + T + p*Z*T = 0 →
          eval Z.coeff (L i) = eval T.coeff (R i)) ∧
      ∀ Z T : WittVector p k, Z + T + p*Z*T = 0 →
        ∑ i ∈ range s, eval Z.coeff (L i) = Z.coeff 0 ^ (s*p^d) := by
  choose A B hab using basicEnds (k := k) (p := p) hs hd hH
  refine ⟨fun i => A (i+1) - A i, fun i => B (i+1) - B i, ?_, ?_⟩
  · intro i hi
    obtain ⟨ha,hb,_,_,he⟩ := hab i hi.le
    obtain ⟨ha',hb',_,_,he'⟩ := hab (i+1) hi
    refine ⟨ha'.sub (ha.mono (Nat.mul_le_mul_right _ (by omega))),
      (hb'.mono (Nat.mul_le_mul_right _ (by omega))).sub hb, ?_⟩
    intro Z T h
    rw [map_sub,map_sub]
    linear_combination he' Z T h - he Z T h
  · intro Z T h
    obtain ⟨_,_,_,hb,he⟩ := hab s le_rfl
    have ha := (hab 0 (Nat.zero_le _)).2.2.1 rfl
    simp_rw [map_sub]
    rw [sum_range_sub (fun i => eval Z.coeff (A i)),ha,map_zero,sub_zero]
    simpa only [hb rfl,map_zero,sub_zero] using he Z T h

lemma convolve (hs : 0 < s) (hd : s ≤ d+1) (hH : d+1 ≤ H)
    (G : ∀ i < s, Span k p H t n m (u+(i+1)*p^d) (v+(s-i)*p^d)) :
    Span k p H (s*p^d+t) n m u v := by
  obtain ⟨L,R,hLR,hL⟩ := partition (k := k) (p := p) hs hd hH
  have Q (i : ℕ) : ∃ U V : MP k, i < s →
      Charged H p n (u+(i+1)*p^d) U ∧ Charged H p m (v+(s-i)*p^d) V ∧
      ∀ Z T : WittVector p k, Z + T + p*Z*T = 0 →
        eval Z.coeff U - eval T.coeff V = Z.coeff 0 ^ t := by
    by_cases hi : i < s
    · obtain ⟨U,V,hUV⟩ := G i hi
      exact ⟨U,V,fun _ => hUV⟩
    · exact ⟨0,0,fun h => (hi h).elim⟩
  choose U V hUV using Q
  refine ⟨∑ i ∈ range s, L i * U i, ∑ i ∈ range s, R i * V i, ?_, ?_, ?_⟩
  · exact Charged.sum fun i hi => Charged.mul (hLR i (mem_range.mp hi)).1
      (hUV i (mem_range.mp hi)).1
  · exact Charged.sum fun i hi => Charged.mul (hLR i (mem_range.mp hi)).2.1
      (hUV i (mem_range.mp hi)).2.1
  intro Z T h
  rw [map_sum,map_sum,← sum_sub_distrib,pow_add,← hL Z T h,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [map_mul,map_mul,← (hLR i (mem_range.mp hi)).2.2 Z T h,← mul_sub,
    (hUV i (mem_range.mp hi)).2.2 Z T h]

lemma multi (hs : 0 < s) (hd : s ≤ d+1) (hH : d+1 ≤ H)
    (G : ∀ j, c ≤ j → j ≤ s*c →
      Span k p H t n m (u+j*p^d) (v+((s+1)*c-j)*p^d)) :
    Span k p H (s*p^d*c+t) n m u v := by
  induction c generalizing u v with
  | zero => simpa using G 0 le_rfl (by simp)
  | succ c ih =>
    rw [Nat.mul_succ, Nat.add_comm (s*p^d*c), Nat.add_assoc]
    refine convolve hs hd hH ?_
    intro i hi
    refine ih ?_
    intro j hj hj'
    have hc : c+1 ≤ j+i+1 := by omega
    have hn : j+i+1 ≤ s*(c+1) := by rw [Nat.mul_succ]; omega
    have hw : (s+1)*(c+1)-(j+i+1) = (s-i)+((s+1)*c-j) := by
      rw [Nat.mul_succ, Nat.succ_mul]
      omega
    have hb := G _ hc hn
    rw [hw, show j+i+1 = (i+1)+j by omega,
      add_mul (i+1), add_mul (s-i), ← Nat.add_assoc u, ← Nat.add_assoc v] at hb
    exact hb

end ABCHeight.WittArc.Spine
