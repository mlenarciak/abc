module
public import MixedDual

/-! Removing powers of the operators from the simultaneous potential criterion. -/

@[expose] public section
noncomputable section

namespace ABCHeight.Mixed

open MvPolynomial
variable {I J K : Type} [Field K] {safe : Mon I → Prop} {w : I → ℕ}
    {W W' : J → ℕ} {E E' : J → Poly I K} {D D' : ℕ}

theorem Potentials.mono (h : Potentials safe w W E D) (hle : D' ≤ D) :
    Potentials safe w W E D' :=
  fun d hd => h d (hd.trans hle)

/-- Removing one power costs only the difference in weights. -/
theorem remove_power (b : J) (k : ℕ) (hs : Lower safe)
    (hE : ∀ a, IsWeightedHomogeneous w (E a) (W a))
    (hb : E' b = (E b)^(k+1)) (hW : W' b = (k+1) * W b)
    (heq : ∀ a, a ≠ b → E' a = E a ∧ W' a = W a)
    (h : Potentials safe w W' E' D') (hd : D + k * W b ≤ D') :
    Potentials safe w W E D := by
  classical
  intro d hdd y hy hc
  let y' (a : J) := if a = b then act (E b ^ k) (y b) else y a
  have hp : IsWeightedHomogeneous w (E b ^ k) (k * W b) := by
    simpa only [smul_eq_mul] using (hE b).pow k
  have hh (a : J) : Layer safe w (W' a) d (y' a) := by
    by_cases ha : a = b
    · subst a
      rw [hW, add_mul, one_mul, show y' b = _ from ite_eq_left rfl]
      exact (hy b).act hs hp
    · rw [(heq a ha).2, show y' a = _ from ite_eq_right ha]
      exact hy a
  have curl : CurlFree E' y' := by
    intro a c
    by_cases ha : a = b
    · subst a
      by_cases hc' : c = b
      · rw [hc']
      rw [hb, (heq c hc').1, show y' b = _ from ite_eq_left rfl, show y' c = _ from ite_eq_right hc',
          pow_succ, act_mul, hc b c, act_comm]
    · by_cases hc' : c = b
      · subst c
        rw [hb, (heq a ha).1, show y' b = _ from ite_eq_left rfl, show y' a = _ from ite_eq_right ha,
            pow_succ, act_mul, hc b a, act_comm (E b ^ k)]
      rw [(heq a ha).1, (heq c hc').1, show y' c = _ from ite_eq_right hc', show y' a = _ from ite_eq_right ha]
      exact hc a c
  obtain ⟨v,hv,hv'⟩ := h d (by omega) y' hh curl
  have hvb (a : J) (ha : a ≠ b) : act (E a) v = y a := by
    simpa only [(heq a ha).1, y', ite_eq_right ha] using hv' a
  let z := y b - act (E b) v
  have hz : Layer safe w (W b) d z :=
    (hy b).sub (by simpa using hv.act hs (hE b))
  have hz0 (a : J) (ha : a ≠ b) : act (E a) z = 0 := by
    unfold z
    rw [act_sub, act_comm, hvb a ha, hc a b, sub_self]
  let z' (a : J) := if a = b then z else 0
  have hz' (a : J) : Layer safe w (W' a) (d + k * W b) (z' a) := by
    by_cases ha : a = b
    · subst a
      rw [show z' b = _ from ite_eq_left rfl, hW, add_mul, one_mul]
      intro m hm
      obtain ⟨h1,h2⟩ := hz m hm
      exact ⟨h1, by omega⟩
    · rw [show z' a = _ from ite_eq_right ha]
      exact Layer.zero
  have cz : CurlFree E' z' := by
    intro a c
    by_cases ha : a = b <;> by_cases hc' : c = b
    · rw [ha,hc']
    · simp [z', ha, hc', (heq c hc').1, hz0 c hc']
    · simp [z', ha, hc', (heq a ha).1, hz0 a ha]
    · simp [z', ha, hc']
  obtain ⟨u,hu,hu'⟩ := h _ (by omega) z' hz' cz
  refine ⟨v + act (E b ^ k) u, hv.add ?_, ?_⟩
  · intro m hm
    obtain ⟨h1,h2⟩ := hu.act hs hp m hm
    exact ⟨h1, by omega⟩
  · intro a
    rw [act_add]
    by_cases ha : a = b
    · subst a
      rw [← act_mul, ← pow_succ', ← hb, hu' b, show z' b = z from ite_eq_left rfl]
      exact add_sub_cancel ..
    · have h0 : act (E a) u = 0 := by
        simpa [z', ha, (heq a ha).1] using hu' a
      rw [hvb a ha, act_comm, h0, act_zero, add_zero]

/-- Simultaneous extraction when all powers have one common weight. -/
theorem extract_all [Fintype J] {P : ℕ} (e : J → ℕ) (he : ∀ a, 0 < e a)
    (hw : ∀ a, e a * W a = P) (hs : Lower safe)
    (hE : ∀ a, IsWeightedHomogeneous w (E a) (W a))
    (h : Potentials safe w (fun _ => P) (fun a => (E a)^(e a)) D')
    (hd : D + Fintype.card J * P ≤ D') : Potentials safe w W E D := by
  classical
  let Wm (s : Finset J) (a : J) := if a ∈ s then W a else P
  let Em (s : Finset J) (a : J) := if a ∈ s then E a else E a ^ e a
  have build (s : Finset J) : Potentials safe w (Wm s) (Em s)
      (D + (Fintype.card J - s.card) * P) := by
    induction s using Finset.induction_on with
    | empty => simpa [Wm, Em] using h.mono hd
    | @insert b s hb ih =>
      have hb' : (e b - 1) + 1 = e b := Nat.sub_add_cancel (he b)
      refine remove_power b (e b - 1) hs ?_ ?_ ?_ ?_ ih ?_
      · intro a
        by_cases ha : a ∈ insert b s
        · simpa only [Em, Wm, ite_eq_left ha] using hE a
        · simpa only [Em, Wm, ite_eq_right ha, smul_eq_mul, hw a] using (hE a).pow (e a)
      · simp [Em, hb, hb']
      · simp [Wm, hb, hb', hw b]
      · intro a ha
        simp [Em, Wm, ha]
      · have hk : (e b - 1) * Wm (insert b s) b ≤ P := by
          simp only [Wm, Finset.mem_insert_self, ite_true]
          exact (Nat.mul_le_mul_right _ (Nat.sub_le (e b) 1)).trans_eq (hw b)
        have hle := Finset.card_le_univ (insert b s)
        rw [Finset.card_insert_of_notMem hb] at hle ⊢
        have hcard : Fintype.card J - s.card = (Fintype.card J - (s.card + 1)) + 1 := by omega
        rw [hcard, add_mul, one_mul]
        omega
  simpa [Wm, Em] using build Finset.univ

end ABCHeight.Mixed
