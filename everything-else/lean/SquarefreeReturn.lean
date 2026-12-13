import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
For a fixed index n and every L ≤ G, two distinct monomials in 841
and -169 are equal at all primes of 1+169·841^n where 841^L = 1.
A small positive integer therefore contains the whole contribution
of those primes to any squarefree divisor.
-/
namespace SquarefreeReturn

private theorem cmp {i j a b : ℕ} (h : 841^i * 169^a = 841^j * 169^b) :
    i ≤ j := by
  by_contra! hji
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hji.le
  rw [pow_add,mul_assoc] at h
  have he := Nat.eq_of_mul_eq_mul_left (show 0 < 841^j by positivity) h
  have hd : 29 ∣ 841^d :=
    dvd_pow (by decide : 29 ∣ 841) (by omega)
  have he' : 29 ∣ 169^b := he ▸ dvd_mul_of_dvd_left hd _
  exact (by decide : ¬ 29 ∣ 169) ((by decide : Nat.Prime 29).dvd_of_dvd_pow he')

private def mark (i j : ℕ) : ℤ := 841^i * (-169)^j

private theorem mark_abs (i j : ℕ) : (mark i j).natAbs = 841^i * 169^j := by
  unfold mark
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow]
  rfl

private theorem mark_bound {s i j : ℕ} (hi : i ≤ s) (hj : j ≤ s) :
    (mark i j).natAbs ≤ (841*169)^s := by
  rw [mark_abs, mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi)
      (Nat.pow_le_pow_right (by decide) hj)

private theorem independent {i j a b : ℕ} (h : mark i a = mark j b) :
    i = j ∧ a = b := by
  have hh := congrArg Int.natAbs h
  rw [mark_abs,mark_abs] at hh
  have he := le_antisymm (cmp hh) (cmp hh.symm)
  subst j
  exact ⟨rfl, Nat.pow_right_injective (by decide : 2 ≤ 169)
    (Nat.eq_of_mul_eq_mul_left (by positivity) hh)⟩


private theorem evaluate {m n s : ℕ} (hm : m ∣ 1+169*841^n)
    (i j : ℕ) (hj : j ≤ s) :
    (mark i (s-j) : ZMod m) = (841:ZMod m)^(i+n*j) * (-169)^s := by
  have he : (841:ZMod m)^n * (-169) = 1 := by
    have hu := (ZMod.natCast_eq_zero_iff _ _).mpr hm
    push_cast at hu
    linear_combination -hu
  have hs : (-169:ZMod m)^s = (-169)^(s-j)*(-169)^j := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  unfold mark
  push_cast
  rw [hs, pow_add, pow_mul]
  calc
    _ = (841:ZMod m)^i * (-169)^(s-j) * ((841:ZMod m)^n * (-169))^j := by
      rw [he, one_pow, mul_one]
    _ = _ := by rw [mul_pow]; ring

/-- All moduli with the given period divide the same small integer. -/
theorem one_period (n L s : ℕ) (hl : 0 < L) (hs : L < (s+1)^2) :
    ∃ c : ℕ, 0 < c ∧ c ≤ 2*(841*169)^s ∧ ∀ m : ℕ, m ∣ 1+169*841^n →
      (841:ZMod m)^L = 1 → m ∣ c := by
  let f : Fin (s+1) × Fin (s+1) → Fin L :=
    fun x => ⟨(x.1.val+n*x.2.val)%L, Nat.mod_lt _ hl⟩
  have hcard : Fintype.card (Fin L) < Fintype.card (Fin (s+1) × Fin (s+1)) := by
    rw [Fintype.card_prod, Fintype.card_fin,Fintype.card_fin]
    rwa [sq] at hs
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have heq : x.1.val+n*x.2.val ≡ y.1.val+n*y.2.val [MOD L] := congrArg Fin.val he
  let A := mark x.1.val (s-x.2.val)
  let B := mark y.1.val (s-y.2.val)
  refine ⟨(A-B).natAbs,Int.natAbs_pos.mpr (sub_ne_zero.mpr ?_),?_,?_⟩
  · intro h
    obtain ⟨h₁,h₂⟩ := independent h
    apply hne
    exact Prod.ext (Fin.ext h₁) (Fin.ext (by omega))
  · apply (Int.natAbs_sub_le A B).trans
    rw [two_mul]
    exact Nat.add_le_add (mark_bound (by omega) (by omega)) (mark_bound (by omega) (by omega))
  · intro m hm hr
    rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    unfold A B
    rw [evaluate hm _ _ (by omega), evaluate hm _ _ (by omega),pow_eq_pow_of_modEq heq hr]


private theorem collect (n G s : ℕ) (hs : G < (s+1)^2) :
    ∃ c : ℕ, 0 < c ∧ c ≤ (2*(841*169)^s)^G ∧ ∀ m : ℕ, m ∣ 1+169*841^n →
      ∀ L : ℕ, 0 < L → L ≤ G → (841:ZMod m)^L = 1 → m ∣ c := by
  induction G with
  | zero =>
    exact ⟨1,by decide,by simp,fun _ _ _ hl hu _ => by omega⟩
  | succ G ih =>
    obtain ⟨a,ha,ha',da⟩ := ih (by omega)
    obtain ⟨b,hb,hb',db⟩ := one_period n (G+1) s (by omega) hs
    refine ⟨a*b, Nat.mul_pos ha hb,?_,?_⟩
    · rw [pow_succ]
      exact Nat.mul_le_mul ha' hb'
    · intro m hm L hL hL' hr
      rcases hL'.eq_or_lt with he|hl
      · subst L
        exact dvd_mul_of_dvd_right (db m hm hr) a
      · exact dvd_mul_of_dvd_left (da m hm L hL (by omega) hr) b

/-- At least one prime of a sufficiently large squarefree divisor does
not return for any step between one and G. -/
theorem long_return {n G s D : ℕ} (hs : G < (s+1)^2)
    (hd : D ∣ 1+169*841^n) (hf : Squarefree D)
    (hbig : (2*(841*169)^s)^G < D) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ D ∧
        ∀ L : ℕ, 0 < L → L ≤ G → (841:ZMod p)^L ≠ 1 := by
  obtain ⟨c,hc,hc',dc⟩ := collect n G s hs
  by_contra! h
  have hdiv : D ∣ c := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hf]
    apply (Nat.prod_primeFactors_dvd_iff hc.ne').mpr
    intro p hp
    obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨L,hL,hL',he⟩ := h p hpr hpd
    exact Nat.mem_primeFactors.mpr ⟨hpr,dc p (hpd.trans hd) L hL hL' he,hc.ne'⟩
  exact hbig.not_ge ((Nat.le_of_dvd hc hdiv).trans hc')

end SquarefreeReturn

#print axioms SquarefreeReturn.one_period
#print axioms SquarefreeReturn.long_return
