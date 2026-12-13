module
public import MixedDual
public import OAI.NumberTheory.ABC.Polar.Retraction

/-! Construct a polynomial retraction from simultaneous potentials, degree by degree. -/

@[expose] public section
noncomputable section

namespace ABCHeight.Mixed

open MvPolynomial OAI.NumberTheory.ABC.Polar
variable {I J K : Type} [Field K] {safe : Mon I → Prop}
    {w : I → ℕ} {W : J → ℕ} {E : J → Poly I K} {D : ℕ}

theorem wt_zero (hw : ∀ i, 0 < w i) {m : Mon I} (hm : wt w m = 0) : m = 0 := by
  ext i
  by_contra hn
  have hh : w i ≤ wt w m := Finsupp.le_weight_of_ne_zero (fun _ => Nat.zero_le _) hn
  exact Nat.not_lt_of_ge (hh.trans_eq hm) (hw i)

abbrev unitMon (a : J) : Mon J := Finsupp.single a 1

@[simp] theorem wt_unit (a : J) : wt W (unitMon a) = W a := by
  simp [unitMon]

theorem wt_strip {m : Mon J} {a : J} (W : J → ℕ) (h : unitMon a ≤ m) :
    wt W (m - unitMon a) + W a = wt W m := by
  rw [← wt_unit (W := W) a, ← map_add, tsub_add_cancel_of_le h]

open scoped Classical in
def face (v : Mon J → Vec I K) (m : Mon J) (a : J) : Vec I K :=
  if unitMon a ≤ m then v (m - unitMon a) else 0

def Program (safe : Mon I → Prop) (w : I → ℕ) (W : J → ℕ)
    (E : J → Poly I K) (D : ℕ) (v : Mon J → Vec I K) : Prop :=
  v 0 0 = 1 ∧ ∀ m, wt W m ≤ D →
    Layer safe w 0 (wt W m) (v m) ∧ ∀ a, act (E a) (v m) = face v m a

theorem corresponding (m : Mon J) (a b : J) :
    (unitMon a ≤ m ∧ unitMon b ≤ m - unitMon a) ↔ unitMon a + unitMon b ≤ m := by
  constructor
  · rintro ⟨ha,hb⟩
    exact (add_le_add_right hb _).trans_eq (add_tsub_cancel_of_le ha)
  · intro h
    obtain ⟨z,hz⟩ := exists_add_of_le h
    rw [hz, add_assoc, add_tsub_cancel_left]
    exact ⟨le_self_add, le_self_add⟩

open scoped Classical in
theorem Program.corner {N : ℕ} {v : Mon J → Vec I K}
    (hv : Program safe w W E N v) (hw : ∀ j, 0 < W j)
    (m : Mon J) (hm : wt W m = N+1) (a b : J) :
    act (E b) (face v m a) =
      if unitMon a + unitMon b ≤ m then v (m - (unitMon a + unitMon b)) else 0 := by
  classical
  by_cases ha : unitMon a ≤ m
  · have hh := wt_strip W ha
    have hh' : wt W (m - unitMon a) ≤ N := by have := hw a; omega
    rw [show face v m a = _ from ite_eq_left ha, (hv.2 _ hh').2 b]
    simp only [face, ← corresponding, ha, true_and, tsub_add_eq_tsub_tsub]
  · simp only [face, act_zero, ← corresponding, ha, false_and, ite_false]

theorem integrate (hs : safe 0) (hW : ∀ j, 0 < W j)
    (hE : ∀ a, IsWeightedHomogeneous w (E a) (W a))
    (h : Potentials safe w W E D) :
    ∃ v, Program safe w W E D v := by
  classical
  suffices hh : ∀ N ≤ D, ∃ v, Program safe w W E N v from hh D le_rfl
  intro N hN
  induction N with
  | zero =>
    let v : Mon J → Vec I K := fun _ n => if n = 0 then 1 else 0
    have hv (m : Mon J) : Layer safe w 0 0 (v m) := by
      intro n hn
      have he : n = 0 := by simpa [v] using hn
      exact ⟨he.symm ▸ hs, by rw [he,map_zero]⟩
    refine ⟨v, by simp [v], ?_⟩
    intro m hm
    refine ⟨by rw [Nat.eq_zero_of_le_zero hm]; exact hv m, ?_⟩
    intro a
    have hn : ¬ unitMon a ≤ m := by
      intro ha
      have := wt_strip W ha
      have := hW a
      omega
    rw [show face v m a = 0 from ite_eq_right hn]
    funext n
    by_contra hne
    obtain ⟨d,hd,hd'⟩ := act_source hne
    have hh := (hv m _ hd').2
    have he : wt w d = W a := hE a (mem_support_iff.mp hd)
    rw [map_add, he] at hh
    have := hW a
    omega
  | succ N ih =>
    obtain ⟨v,hv⟩ := ih (by omega)
    have make (m : Mon J) (hm : wt W m = N+1) :
        ∃ u, Layer safe w 0 (wt W m) u ∧ ∀ a, act (E a) u = face v m a := by
      refine h _ (hm.trans_le hN) (face v m) ?_ ?_
      · intro a
        by_cases ha : unitMon a ≤ m
        · rw [show face v m a = _ from ite_eq_left ha]
          intro d hd
          have hh := wt_strip W ha
          have hp := hW a
          obtain ⟨h1,h2⟩ := (hv.2 (m - unitMon a) (by omega)).1 _ hd
          exact ⟨h1, by omega⟩
        · rw [show face v m a = _ from ite_eq_right ha]
          exact Layer.zero
      · intro a b
        rw [hv.corner hW m hm b a, hv.corner hW m hm a b, add_comm (unitMon a)]
    choose nxt hnext using make
    let u : Mon J → Vec I K := fun m => if hm : wt W m = N+1 then nxt m hm else v m
    have old (m : Mon J) (hm : wt W m ≤ N) : u m = v m := dite_eq_right (by omega)
    have hf (m : Mon J) (hm : wt W m ≤ N+1) (a : J) : face u m a = face v m a := by
      unfold face
      split
      · rename_i ha
        have := wt_strip W ha
        have := hW a
        exact old _ (by omega)
      · rfl
    refine ⟨u, by rw [old 0 (by simp)]; exact hv.1, ?_⟩
    intro m hm
    have he : face u m = face v m := funext (hf m hm)
    rw [he]
    rcases Nat.eq_or_lt_of_le hm with hh | hh
    · rw [show u m = nxt m hh from dite_eq_left hh]
      exact hnext m hh
    · rw [old m (by omega)]
      exact hv.2 m (by omega)

end ABCHeight.Mixed
