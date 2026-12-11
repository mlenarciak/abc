import PellLucasBlocks

/-!
Projective coordinates attached to a prime of odd Pell rank.
This construction works for either Frobenius action. See Note 85.
-/

namespace PellLucasSymbols
namespace Torus

open ProjectiveCharacter
variable (u : ℕ) {q P : ℕ}

def x (q r : ℕ) : ZMod q := X u r
def y (q r : ℕ) : ZMod q := Y u r
def c (q : ℕ) : ZMod q := (u : ZMod q) ^ 2 + 1

@[simp] theorem x_zero : x u q 0 = 1 := by simp [x]
@[simp] theorem y_zero : y u q 0 = 0 := by simp [y]

theorem x_add (q r t : ℕ) :
    x u q (r+t) = x u q r * x u q t + c u q * y u q r * y u q t := by
  simp [x, y, c, X_add]

theorem y_add (q r t : ℕ) :
    y u q (r+t) = x u q r * y u q t + y u q r * x u q t := by
  simp [x, y, Y_add]

theorem norm (q : ℕ) {r : ℕ} (hr : Even r) :
    x u q r ^ 2 - c u q * y u q r ^ 2 = 1 := by
  have hn := congrArg (fun z : ℤ => (z : ZMod q)) (norm_identity u r)
  rw [hr.neg_one_pow] at hn
  push_cast at hn
  exact hn

theorem y_eq_zero (q r : ℕ) : y u q r = 0 ↔ q ∣ S u r := by
  rw [y, ← S_cast, Int.cast_natCast, ZMod.natCast_eq_zero_iff]

theorem c_ne (hd : ¬q ∣ u ^ 2 + 1) : c u q ≠ 0 := by
  simpa [c] using mt (ZMod.natCast_eq_zero_iff _ _).mp hd

theorem at_rank (ho : Odd P) (hd : q ∣ S u P) :
    y u q P = 0 ∧ x u q P ^ 2 = -1 := by
  have hz := (y_eq_zero u q P).mpr hd
  refine ⟨hz, ?_⟩
  have hn := congrArg (fun z : ℤ => (z : ZMod q)) (norm_identity u P)
  rw [ho.neg_one_pow] at hn
  push_cast at hn
  change x u q P ^ 2 - c u q * y u q P ^ 2 = -1 at hn
  simpa [hz] using hn

theorem period (ho : Odd P) (hd : q ∣ S u P) :
    Function.Periodic (fun r : ℕ => (x u q (4*r), y u q (4*r))) P := by
  obtain ⟨hy, hx⟩ := at_rank u ho hd
  have h2x : x u q (P+P) = -1 := by rw [x_add, hy, ← pow_two, hx]; ring
  have h2y : y u q (P+P) = 0 := by rw [y_add, hy]; ring
  intro r
  dsimp only
  rw [mul_add, show 4*P=P+P+(P+P) by ring, x_add, y_add _ _ (4*r), x_add _ _ (P+P),
    y_add _ _ (P+P), h2x, h2y]
  simp

def columns (q : ℕ) (i : Fin P) : ZMod q × ZMod q :=
  (x u q (4*i.val), y u q (4*i.val))

def twists (q : ℕ) (i : Fin P) : ZMod q × ZMod q :=
  (c u q * y u q (4*i.val), x u q (4*i.val))

variable [NeZero P]

omit [NeZero P] in
private theorem at_sum (ho : Odd P) (hd : q ∣ S u P) (i j : Fin P) :
    columns u q (i+j) = (x u q (4*(i.val+j.val)), y u q (4*(i.val+j.val))) := by
  rw [columns, Fin.val_add]
  by_cases h : i.val + j.val < P
  · rw [Nat.mod_eq_of_lt h]
  · have hh : i.val + j.val - P < P := by omega
    rw [Nat.mod_eq_sub_mod (by omega : P ≤ i.val+j.val), Nat.mod_eq_of_lt hh]
    have hper := period u ho hd (i.val+j.val-P)
    rw [Nat.sub_add_cancel (by omega : P ≤ i.val+j.val)] at hper
    exact hper.symm

theorem difference (ho : Odd P) (hd : q ∣ S u P) (i j : Fin P) :
    let a := columns u q i
    let b := columns u q j
    a.1 * b.1 - c u q * a.2 * b.2 = x u q (4*(i-j).val) ∧
    a.2 * b.1 - a.1 * b.2 = y u q (4*(i-j).val) := by
  dsimp only
  have he := at_sum u ho hd (i-j) j
  rw [sub_add_cancel, mul_add, x_add, y_add _ _ (4*(i-j).val)] at he
  rw [he, columns]
  dsimp only
  have hn := norm u q (show Even (4*j.val) from (by decide : Even 4).mul_right _)
  constructor
  · linear_combination x u q (4*(i-j).val) * hn
  · linear_combination y u q (4*(i-j).val) * hn

omit [NeZero P] in
theorem nonzero_x [Fact q.Prime] (ho : Odd P) (hd : q ∣ S u P) (r : ℕ) :
    x u q (4*r) ≠ 0 := by
  intro hz
  have hx : ∀ i : ℕ, Odd i → x u q (4*(r*i)) = 0 := by
    intro i hi
    obtain ⟨k, rfl⟩ := hi
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [show 4*(r*(2*(k+1)+1)) = 4*(r*(2*k+1))+(4*r+4*r) by ring, x_add, ih,
        y_add, hz]
      ring
  have hper := (period u ho hd).nsmul r 0
  simp only [smul_eq_mul, zero_add] at hper
  have h1 := congrArg Prod.fst hper
  change x u q (4*(r*P)) = x u q (4*0) at h1
  simp [hx P ho] at h1

theorem separate [Fact q.Prime] (ho : Odd P) (hN : ¬q ∣ u ^ 2 + 1)
    (hr : ∀ k : ℕ, P ∣ k ↔ q ∣ S u k) :
    Separate (Sum.elim (columns u q : Fin P → _) (twists u q : Fin P → _)) := by
  have hd := (hr P).mp (dvd_refl _)
  have hc := c_ne u hN
  have hxy (i j : Fin P) (hij : i ≠ j) :
      (columns u q i).1 * (columns u q j).2 ≠ (columns u q i).2 * (columns u q j).1 := by
    intro he
    have hz := (difference u ho hd i j).2
    rw [he, sub_self] at hz
    have hdiv := (hr _).mpr ((y_eq_zero _ _ _).mp hz.symm)
    have hcop : P.Coprime 4 := by simpa using (Nat.coprime_two_right.mpr ho).pow_right 2
    have h0 := Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hdiv) (i-j).isLt
    exact hij (sub_eq_zero.mp (Fin.val_eq_zero_iff.mp h0))
  have hxx (i j : Fin P) :
      (columns u q i).1 * (twists u q j).2 ≠ (columns u q i).2 * (twists u q j).1 := by
    intro he
    apply nonzero_x u ho hd (i-j).val
    rw [← (difference u ho hd i j).1]
    unfold columns twists at *
    dsimp only at *
    linear_combination he
  intro i j hij
  rcases i with i | i <;> rcases j with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr]
  · exact hxy i j (fun h => hij (by rw [h]))
  · exact hxx i j
  · intro h
    exact hxx j i (by rw [mul_comm, ← h, mul_comm])
  · intro h
    apply hxy i j (fun h => hij (by rw [h]))
    apply mul_left_cancel₀ hc
    unfold twists at h
    unfold columns
    dsimp only at h ⊢
    linear_combination -h

theorem entry_column [Fact q.Prime] (ho : Odd P) (hd : q ∣ S u P) (i j : Fin P) :
    entry (c u q) (columns u q i) (columns u q j) =
      quadraticChar (ZMod q) (2 * x u q (4*(i-j).val)) := by
  rw [entry, traceForm, (difference u ho hd i j).1]

theorem entry_twist [Fact q.Prime] (ho : Odd P) (hd : q ∣ S u P) (i j : Fin P) :
    entry (c u q) (twists u q i) (columns u q j) =
      quadraticChar (ZMod q) (2 * c u q * y u q (4*(i-j).val)) := by
  rw [entry, traceForm, ← (difference u ho hd i j).2]
  unfold twists columns
  congr 1
  dsimp only
  ring

end Torus

open scoped NumberTheorySymbols
open ProjectiveCharacter
namespace Torus

variable (u : ℕ) {p q a z : ℕ} [hq : Fact q.Prime]

/-- At a prime carrying the entire squarefree part of the unscaled
layer, every coefficient with odd index prime to p is a square
modulo q. -/
theorem first_symbol (hp : p.Prime) (ho : Odd p)
    (he : S (tracePart u (p ^ a)) p = q * z ^ 2)
    {r : ℕ} (hr : Odd r) (hrp : ¬p ∣ r) :
    quadraticChar (ZMod q) (y u q r) = 1 := by
  have hcp := (hp.coprime_iff_not_dvd.mpr hrp).symm
  have hh := symbol_one u hr (ho.pow.mul ho) ((hcp.pow_right a).mul_right hcp)
  have he0 : q * z ^ 2 ≠ 0 := he ▸ (S_odd (tracePart u (p ^ a)) ho).pos.ne'
  rw [S_composition u ho.pow, he, jacobiSym.mul_right' _ (S_odd u ho.pow).pos.ne' he0,
    symbol_one u hr ho.pow (hcp.pow_right a), one_mul,
    jacobiSym.mul_right' _ hq.out.ne_zero (right_ne_zero_of_mul he0), jacobiSym.pow_right] at hh
  have hc : J(S u r | z) ^ 2 = 1 := by
    rcases jacobiSym.trichotomy (S u r) z with h | h | h
    · rw [h] at hh
      norm_num at hh
    · rw [h, one_pow]
    · rw [h]
      norm_num
  rw [hc, mul_one] at hh
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym] at hh
  rw [y, ← S_cast]
  exact hh

private theorem residue_sign (hp : p.Prime) (ho : Odd p)
    (he : S (tracePart u (p ^ a)) p = q * z ^ 2)
    {r : ℕ} (hr : Even r) (hrp : ¬p ∣ r) :
    quadraticChar (ZMod q) (y u q (r+p^(a+1))) = 1 := by
  have hn : ¬p ∣ r + p^(a+1) :=
    fun h => hrp ((Nat.dvd_add_iff_left (dvd_pow_self p (Nat.succ_ne_zero a))).mpr h)
  exact first_symbol u hp ho he (hr.add_odd ho.pow) hn

omit hq in
theorem at_power (ho : Odd p) (he : S (tracePart u (p ^ a)) p = q * z ^ 2) :
    q ∣ S u (p ^ (a+1)) := by
  rw [pow_succ, S_composition u ho.pow, he]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem trace_unit (hp : p.Prime) (ho : Odd p)
    (he : S (tracePart u (p ^ a)) p = q * z ^ 2) {r : ℕ} (hr : ¬p ∣ r) :
    quadraticChar (ZMod q) (2 * x u q (4*r)) = 1 := by
  have hc := (Nat.coprime_two_right.mpr ho)
  have h4 : Even (4*r) := (by decide : Even 4).mul_right _
  have hpr : ¬p ∣ 4*r := hp.coprime_iff_not_dvd.mp
    ((show p.Coprime 4 by simpa using hc.pow_right 2).mul_right (hp.coprime_iff_not_dvd.mpr hr))
  have h8 : ¬p ∣ 4*r+4*r := by
    rw [← two_mul]
    exact hp.coprime_iff_not_dvd.mp (hc.mul_right (hp.coprime_iff_not_dvd.mpr hpr))
  have hs := residue_sign u hp ho he h4 hpr
  have ht := residue_sign u hp ho he (h4.add h4) h8
  have hy := (at_rank u ho.pow (at_power u ho he)).1
  have hmul : y u q (4*r+4*r+p^(a+1)) = 2 * x u q (4*r) * y u q (4*r+p^(a+1)) := by
    rw [y_add, hy, mul_zero, zero_add, y_add, y_add _ _ (4*r) (p^(a+1)), hy]
    ring
  rw [hmul, map_mul, hs, mul_one] at ht
  exact ht

theorem trace_all (hp : p.Prime) (ho : Odd p) (a : ℕ)
    (he : S (tracePart u (p ^ a)) p = q * z ^ 2) {r : ℕ} (hr : ¬p^(a+1) ∣ r) :
    quadraticChar (ZMod q) (2 * x u q (4*r)) = 1 := by
  induction a generalizing u r with
  | zero =>
    rw [pow_one] at hr
    exact trace_unit u hp ho he hr
  | succ a ih =>
    by_cases h : p ∣ r
    case neg => exact trace_unit u hp ho he h
    obtain ⟨k, rfl⟩ := h
    have hk : ¬p ^ (a+1) ∣ k := by
      intro hd
      exact hr (by rw [pow_succ' _ (a+1)]; exact mul_dvd_mul (dvd_refl _) hd)
    have he' : S (tracePart (tracePart u p) (p ^ a)) p = q * z ^ 2 := by
      rw [← trace_composition u ho, ← pow_succ']
      exact he
    rw [show 4*(p*k) = p*(4*k) by ring, x, (composition u ho _).1]
    exact ih _ he' hk

theorem twist_unit (hp : p.Prime) (ho : Odd p)
    (he : S (tracePart u (p ^ a)) p = q * z ^ 2) {r : ℕ} (hr : ¬p ∣ r) :
    quadraticChar (ZMod q) (2 * c u q * y u q (4*r)) =
      quadraticChar (ZMod q) (2 * c u q * x u q (p ^ (a+1))) := by
  have hc : p.Coprime 4 := by simpa using (Nat.coprime_two_right.mpr ho).pow_right 2
  have hpr : ¬p ∣ 4*r := hp.coprime_iff_not_dvd.mp (hc.mul_right (hp.coprime_iff_not_dvd.mpr hr))
  have hs := residue_sign u hp ho he ((by decide : Even 4).mul_right _) hpr
  have ⟨hy, hx⟩ := at_rank u ho.pow (at_power u ho he)
  have hn : x u q (p^(a+1)) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at hx
    exact (neg_ne_zero.mpr one_ne_zero) hx.symm
  rw [y_add, hy, mul_zero, zero_add, map_mul] at hs
  have hsq : quadraticChar (ZMod q) (x u q (p^(a+1))) ^ 2 = 1 := by
    rw [← map_pow, quadraticChar_sq_one' hn]
  rw [map_mul, map_mul _ (2 * c u q)]
  congr 1
  calc
    _ = _ := (mul_one (quadraticChar (ZMod q) (y u q (4*r)))).symm
    _ = _ := by rw [← hsq, pow_two, ← mul_assoc, hs, one_mul]

end Torus
end PellLucasSymbols

#print axioms PellLucasSymbols.Torus.separate
#print axioms PellLucasSymbols.Torus.first_symbol
#print axioms PellLucasSymbols.Torus.trace_all
#print axioms PellLucasSymbols.Torus.twist_unit
