import WittFourFace
import WittFirstStair

/-! # The initial forbidden interval controls the first residual digit -/

noncomputable section
namespace ABCHeight.WittArc

open Finset Polynomial
variable {k : Type*} [Field k] [Infinite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {h n m N i x y a b D : ℕ} {Q : MP k} {z d : Exp}

omit [Fact p.Prime] in
lemma early_stair {t : ℕ} {e : Exp} (hp : 0 < p)
    (ht : h*t < p^(h-1)) (hh : 0 < h)
    (hw : wt p e = p^h*n+p*t)
    (hs : stairWt p h e+p*y = (h+1)*(p*t)) : t ≤ y := by
  by_contra! hlt
  have ht' := Nat.mul_lt_mul_of_pos_left hlt hp
  have he : stairWt p h e+((h+1)*(p^h*n)+p*y) = (h+1)*(p^h*n+p*t) := by
    rw [mul_add]
    omega
  have hl := first_stair hw he (Nat.le_add_right ..) (Nat.add_lt_add_left ht' _)
  have hc : lowerCapacity p h (p*t) ≤ h*(p*t) := by
    conv_rhs => rw [← card_range h,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro j _
    exact Nat.mul_div_le ..
  have hv := Nat.mul_lt_mul_of_pos_left ht hp
  rw [← pow_succ',Nat.sub_add_cancel hh,mul_left_comm p h t] at hv
  omega

omit [Infinite k] in
lemma Flag.early_face (F : Flag p h n m Q z N i d)
    (gap : StretchGapAt k p h Q z N) (hh : 0 < h)
    (hi : i = p^h*z h+p*tailWt p d+p*x)
    (hD : Index p i d = (h+1)*(p^h*z h)+p*y)
    (u : EndTerm) (hu : u ∈ endFace p N (residueIndex p Q z) (chart p h Q) i d)
    (hv : h*(x+deltaFace d u) < p^(h-1)) :
    x+deltaFace d u ≤ y := by
  have hb : ¬ p ∣ (tailWt p d).choose 0 := by
    rw [Nat.choose_zero_right]
    exact (Fact.out : p.Prime).not_dvd_one
  obtain ⟨e,hw,hs⟩ := gap F hh hi hD u hu 0 hb
  rw [Nat.add_zero] at hw hs
  exact early_stair (Fact.out : p.Prime).pos hv hh hw hs

lemma Flag.early_residue (F : Flag p h n m Q z N i d)
    (gap : StretchGapAt k p h Q z N) (hh : 0 < h)
    (hi : i = p^h*z h+p*tailWt p d+p*x)
    (hD : Index p i d = (h+1)*(p^h*z h)+p*y)
    (hn : n = i+p*a) (hm : m = i+p*b)
    (hadd : d 0+D = a+b)
    (hs : h*(x+y+D+1) < p^(h-1))
    (ha : a ≤ d 0) : a%p ≤ y+D := by
  let B := y+D+2
  have hlen : D+y+1 < B := by unfold B; omega
  have hdeg := F.lead.endPoly_upper F.other F.endSize
  rw [hm] at hdeg
  apply F.lead.derivative_gap hdeg hadd ha _ hlen
  · intro u hu hb
    have ht : h*(x+deltaFace d u) < p^(h-1) := by
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by unfold B at hb; omega)) hs
    have := F.early_face gap hh hi hD u hu ht
    omega
  · intro u hu
    have hle := F.small u.1 (endFace_mem.mp hu).1.1.1
    rw [(F.lead.face_index hu).1,hn] at hle
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left hle)
      (Fact.out : p.Prime).pos

omit [Fact p.Prime] in
lemma early_budgets {k₀ T I : ℕ} (ht : p ∣ T) (hk : p ∣ k₀)
    (hx : I = k₀+T+x) (hy : I+d 0+T = (h+1)*k₀+y)
    (hadd : d 0 + D = a+b)
    (hcase : a ≤ d 0 → a%p ≤ y+D) :
    (I+a)%p ≤ x+y+D := by
  by_cases ha : a ≤ d 0
  · obtain ⟨r,hr⟩ := dvd_add hk ht
    rw [hx,hr,add_assoc,Nat.mul_add_mod,← Nat.add_mod_mod]
    exact (Nat.mod_le ..).trans (by have := hcase ha; omega)
  · obtain ⟨r,hr⟩ := ht
    obtain ⟨s,hs⟩ := dvd_mul_of_dvd_right hk (h+1)
    have he : I+a+p*r = p*s+(y+(a-d 0)) := by omega
    rw [← Nat.add_mul_mod_self_left (I+a) p r,he,Nat.mul_add_mod]
    exact (Nat.mod_le ..).trans (by omega)

end ABCHeight.WittArc
