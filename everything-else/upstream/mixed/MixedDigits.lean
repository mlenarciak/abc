module
public import MixedDual

/-! Separating high powers from independent low residues. -/

@[expose] public section
noncomputable section

namespace ABCHeight.Mixed

open MvPolynomial
variable {I J K : Type} [Field K] [Fintype I]

def low (t : I → ℕ) (m : Mon I) : Mon I :=
  Finsupp.equivFunOnFinite.symm (fun i => m i % t i)

def high (t : I → ℕ) (m : Mon I) : Mon I :=
  Finsupp.equivFunOnFinite.symm (fun i => m i / t i)

def pack (t : I → ℕ) (r m : Mon I) : Mon I :=
  Finsupp.equivFunOnFinite.symm (fun i => r i + t i * m i)

theorem low_apply (t : I → ℕ) (m : Mon I) (i : I) : low t m i = m i % t i := rfl
theorem high_apply (t : I → ℕ) (m : Mon I) (i : I) : high t m i = m i / t i := rfl
theorem pack_apply (t : I → ℕ) (r m : Mon I) (i : I) :
    pack t r m i = r i + t i * m i := rfl

theorem pack_cancel (t : I → ℕ) (m : Mon I) :
    pack t (low t m) (high t m) = m := by
  ext i
  exact Nat.mod_add_div _ _

theorem low_pack {t : I → ℕ} {r : Mon I} (hr : ∀ i, r i < t i) (m : Mon I) :
    low t (pack t r m) = r := by
  ext i
  rw [low_apply, pack_apply, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hr i)]

theorem high_pack {t : I → ℕ} {r : Mon I} (hr : ∀ i, r i < t i) (m : Mon I) :
    high t (pack t r m) = m := by
  ext i
  have ht : 0 < t i := Nat.lt_of_le_of_lt (Nat.zero_le _) (hr i)
  rw [high_apply, pack_apply, Nat.add_mul_div_left _ _ ht, Nat.div_eq_of_lt (hr i), zero_add]

theorem pack_add_unit (t : I → ℕ) (r m : Mon I) (i : I) :
    pack t r (m + Finsupp.single i 1) = pack t r m + Finsupp.single i (t i) := by
  classical
  ext j
  by_cases h : i = j <;> simp [pack_apply, h, mul_add, add_assoc]

theorem wt_sum (w : I → ℕ) (m : Mon I) : wt w m = ∑ i, m i * w i := by
  simp only [wt, Finsupp.weight_eq_sum, smul_eq_mul]

theorem pack_weight {P : ℕ} {w t : I → ℕ} (htw : ∀ i, t i * w i = P)
    (r m : Mon I) :
    wt w (pack t r m) = wt w r + wt (fun _ => 1) m * P := by
  simp only [wt_sum, pack_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (t i), mul_assoc, htw]

theorem lift_digits {P D H : ℕ} {t w : I → ℕ} {A B : J → Poly I K}
    {safe : Mon I → Prop} (htw : ∀ i, t i * w i = P)
    (ht : ∀ i, 0 < t i) (hp : 0 < P) (hD : D / P ≤ H)
    (hAB : ∀ a v r m, act (B a) v (pack t r m) =
          act (A a) (fun u => v (pack t r u)) m)
    (h : Potentials safe (fun _ => 1) (fun _ => 1) A H) :
    Potentials (fun m => safe (high t m)) w (fun _ => P) B D := by
  intro d hd y hy hc
  have row (r : Mon I) (hr : ∀ i, r i < t i) :
      ∃ v, (∀ m, v m ≠ 0 → safe m ∧ wt w (pack t r m) = d) ∧
        ∀ a m, act (A a) v m = y a (pack t r m) := by
    let y' (a : J) (m : Mon I) := y a (pack t r m)
    have hmode (a : J) (m : Mon I) (hym : y' a m ≠ 0) :
        safe m ∧ wt w r + (wt (fun _ => 1) m + 1) * P = d := by
      obtain ⟨h1,h2⟩ := hy a _ hym
      rw [high_pack hr] at h1
      rw [pack_weight htw] at h2
      exact ⟨h1, by rw [add_mul, one_mul, ← add_assoc, h2]⟩
    by_cases hz : ∀ a m, y' a m = 0
    · exact ⟨0,fun _ hn => False.elim (hn rfl),fun a m => by rw [act_zero]; exact (hz a m).symm⟩
    push Not at hz
    obtain ⟨b,n,hn⟩ := hz
    let l := wt (fun _ => 1) n + 1
    have hl : wt w r + l * P = d := (hmode b n hn).2
    have hl' : l ≤ H := by
      have hh : l * P ≤ D := by omega
      exact ((Nat.le_div_iff_mul_le hp).mpr hh).trans hD
    have hy' (a : J) : Layer safe (fun _ => 1) 1 l (y' a) := by
      intro m hm
      obtain ⟨h1,h2⟩ := hmode a m hm
      exact ⟨h1, Nat.eq_of_mul_eq_mul_right hp (Nat.add_left_cancel (h2.trans hl.symm))⟩
    have hc' : CurlFree A y' := by
      intro a b
      funext m
      unfold y'
      rw [← hAB, ← hAB, hc a b]
    obtain ⟨v,hv,hv'⟩ := h l hl' y' hy' hc'
    refine ⟨v, ?_, fun a m => congrFun (hv' a) m⟩
    intro m hm
    obtain ⟨h1,h2⟩ := hv _ hm
    rw [add_zero] at h2
    exact ⟨h1, by rw [pack_weight htw, h2, hl]⟩
  choose v hv hv' using row
  let z : Vec I K := fun n => v (low t n) (fun i => Nat.mod_lt _ (ht i)) (high t n)
  have hz (r : Mon I) (hr : ∀ i, r i < t i) :
      (fun m => z (pack t r m)) = v r hr := by
    funext m
    have vz (n : Mon I) (u : Mon I) (hu : ∀ i, u i < t i)
        (he : low t n = u) : z n = v u hu (high t n) := by subst u; rfl
    rw [vz _ r hr (low_pack hr _), high_pack hr]
  refine ⟨z, ?_, ?_⟩
  · intro m hm
    have hh := hv (low t m) (fun i => Nat.mod_lt _ (ht i)) _ hm
    rw [pack_cancel] at hh
    exact ⟨hh.1, by rw [add_zero, hh.2]⟩
  · intro a
    funext m
    rw [← pack_cancel t m, hAB, hz _ (fun i => Nat.mod_lt _ (ht i))]
    exact hv' _ _ _ _

end ABCHeight.Mixed
