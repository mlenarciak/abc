import WittPentEval
import WittFourInverse

/-! # The polynomial chart Z = X + pZX -/

noncomputable section
namespace ABCHeight.WittArc.Pent

open WittVector Finset MvPolynomial
variable {k : Type*} [Field k] {p n m j : ℕ} [Fact p.Prime] {P Q : MP k}

def Twin (p : ℕ) [Fact p.Prime] (P Q : MP k) : Prop :=
  ∀ Z V : WittVector p k, Z = V+(p : WittVector p k)*Z*V →
    eval Z.coeff P = eval V.coeff Q

lemma Twin.to_presents (H : Twin p P Q) (hQ : Cost p m Q) :
    Presents p P (flipChart p k Q) := by
  intro U V hu hv he
  let Z := drop U
  let T := drop V
  have uh : 1 + verschiebung Z = U := by
    simpa only [hu,map_one] using split_W U
  have vh : 1 + verschiebung T = V := by
    simpa only [hv,map_one] using split_W V
  have hz : Z + T + (p : WittVector p k)*Z*T = 0 := by
    apply verschiebung_injective p k
    apply add_left_cancel (a := 1)
    rw [← principal_mul,uh,vh,map_zero,add_zero,he]
  change eval Z.coeff P = eval T.coeff (flipChart p k Q)
  rw [flip_eval hQ T]
  apply H
  linear_combination hz

def inv (p : ℕ) [Fact p.Prime] (i : ℕ) : MP k := flipChart p k (oppCoord p i)

variable [CharP k p] [Infinite k]

lemma box_opp (hj : j < 4) : Box p ((j+1)*p^j) (oppCoord p j : MP k) := by
  intro e he
  refine ⟨fun i hi => (inverseTerm_fits j 1 he i hi).trans_le hj,?_⟩
  simpa only [mul_one] using inverseTerm_weight j 1 e he

lemma box_gap (hj : j < 4) :
    Box p (j*p^j) ((oppCoord p j : MP k) - (oppCoord p 0)^((j+1)*p^j)) := by
  intro e he
  have hfit : Fits 4 e := by
    by_cases hc : e ∈ (oppCoord p j : MP k).support
    · exact (box_opp hj _ hc).1
    have hh : e ∈ ((oppCoord p 0 : MP k)^((j+1)*p^j)).support := by
      by_contra ht
      rw [mem_support_iff] at he
      exact he (by simp [notMem_support_iff.mp hc,notMem_support_iff.mp ht])
    exact ((box_opp (by decide : 0 < 4)).pow _ _ hh).1
  have hv := (zero_block (k := k) (p := p) 0 ((j+1)*p^j) (p^j)).val
  have hg := inverseTerm_gap (p := p) (k := k) j
  have hb := hg.cancel hv (Nat.le_mul_of_pos_left _ (Nat.succ_pos j))
  rw [Nat.succ_mul,Nat.add_sub_cancel] at hb
  refine ⟨hfit,hb e ?_⟩
  simpa only [oppCoord,inverseTerm,pow_one,Nat.succ_mul] using he

omit [CharP k p] [Infinite k] in
lemma inv_zero : (inv p 0 : MP k) = X 0 := by
  have h : (-(point p k)).coeff 0 = -X 0 := by
    have hv := map_neg (WittVector.constantCoeff : WittVector p (MP k) →+* MP k) (point p k)
    exact hv
  rw [inv,oppCoord_zero,map_neg,flipChart,eval₂Hom_X',h,neg_neg]

lemma inv_bound (hj : j < 4) : Box p ((j+1)*p^j) (inv p j : MP k) :=
  (box_opp hj).flip

lemma inv_gap (hj : j < 4) :
    Box p (j*p^j) ((inv p j : MP k) - X 0^((j+1)*p^j)) := by
  have H := (box_gap (p := p) (k := k) hj).flip
  rw [map_sub,map_pow,← inv,← inv,inv_zero] at H
  exact H

lemma inv_eval (hj : j < 4) : Twin p (X j : MP k) (inv p j) := by
  intro Z V hv
  rw [inv,flip_eval (box_opp hj) V]
  apply (oppCoord_presents _ _).onInverse
  linear_combination hv

end ABCHeight.WittArc.Pent
