module

public import BezoutSlots
import all OAI.NumberTheory.ABC.Effective.Rational.Replacement

@[expose] public section
noncomputable section

namespace ABCHeight.Shift.Setup
open OAI.NumberTheory OAI.NumberTheory.ABC OAI.NumberTheory.ABC.DigitTransport
open Real ABC.Rational Probes ABC.Effective.Rational MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

namespace Spare

theorem small_bezout (t : Triple) :
    ∃ m n : ℕ, m ≤ t.c ∧ n ≤ t.c ∧ m*t.a = n*t.b+1 := by
  have ha := t.apos
  have hb := t.bpos
  have hab := t.ab
  have hc := t.bc
  by_cases h : 1 < t.b
  · obtain ⟨m, hm, he⟩ := Nat.exists_mul_mod_eq_one_of_coprime t.cop h
    let n := t.a*m/t.b
    have eq : m*t.a = n*t.b+1 := by
      have hh := Nat.mod_add_div (t.a*m) t.b
      rw [he, add_comm, mul_comm t.b] at hh
      rw [mul_comm m t.a]
      exact hh.symm
    have hn : n ≤ t.a := by
      refine le_of_mul_le_mul_right ?_ hb
      exact (show n*t.b ≤ m*t.a by omega).trans
        ((Nat.mul_le_mul_right _ hm.le).trans_eq (Nat.mul_comm ..))
    exact ⟨m,n,by omega,by omega,eq⟩
  exact ⟨1,0,by omega,by omega,by simp [show t.a=1 by omega]⟩

variable (P : Param) (t : Triple)

lemma room_digit {v : ℕ} (h : v ≤ t.c) :
    (v : ℝ) < exp (((P.k+1:ℕ):ℝ)*step P t) := by
  have h0 := step_pos P t
  rw [Nat.cast_add,Nat.cast_one,add_mul,k_step,one_mul]
  have hs : (t.c:ℝ) = exp t.H := (exp_log (Nat.cast_pos.mpr t.cpos)).symm
  exact (Nat.cast_le.mpr h).trans_lt (hs.trans_lt (exp_lt_exp.mpr (by linarith)))

def onePos (P : Param) : Fin (P.k+1) :=
  ⟨1, Nat.succ_lt_succ (Nat.cast_pos.mp (k_pos P))⟩

def basePos : P.Axis := place P (2, 0)
def scalePos : P.Axis := place P (2, onePos P)
def aux (i : Fin 3) : MvPolynomial P.Axis ℤ :=
  Digits.poly (basePos P) (fun j : Fin (P.k+1) => place P (i,j))

lemma scalePos_away (c : P.Code) (r : Record P t) (h : c = r.c)
    (i : Fin 3) (x : Fin P.E) (j : Fin (len c i x)) :
    scalePos P ≠ coord c i x j := by
  subst c
  exact away r i x j _

theorem extended :
    ∃ r : Record P t, r.z (scalePos P) = 1 ∧
      eval r.z (aux P 0 * (digitForm r.c).a 0 - aux P 1 * (digitForm r.c).a 1) = 1 := by
  classical
  obtain ⟨r⟩ := exists_record P t
  obtain ⟨m,n,hm,hn,he⟩ := small_bezout t
  obtain ⟨u,hu⟩ := Digits.write (basePos P)
    (fun j => place P (0,j)) (room_digit P t hm)
  obtain ⟨v,hv⟩ := Digits.write (basePos P)
    (fun j => place P (1,j)) (room_digit P t hn)
  let b := Digits.base (step P t)
  let cells (q : Slot P) : ℤ :=
    if q.1 = 0 then (u q.2).val else if q.1 = 1 then (v q.2).val
    else if q.2.val = 0 then b else 1
  let z := Function.extend (place P) cells r.z
  have hz (q : Slot P) : z (place P q) = cells q :=
    (all_places P).extend_apply _ _ _

  have hb : z (basePos P) = b := by simp [basePos,hz,cells]
  have hl : z (scalePos P) = 1 := by simp [scalePos,hz,cells,onePos]
  have hu' : eval z (aux P 0) = m := hu z hb (by intro j; simp [hz,cells])
  have hv' : eval z (aux P 1) = n := hv z hb (by intro j; simp [hz,cells])
  have hs (j : P.Axis) : |(z j:ℝ)| ≤ exp (step P t) + 1 := by
    by_cases hj : ∃ q, place P q = j
    · obtain ⟨q,rfl⟩ := hj
      rw [hz]
      have h_digit (d : Fin b) : |((d.val:ℤ):ℝ)| ≤ exp (step P t)+1 := by
        rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
        exact (Nat.cast_le.mpr d.isLt.le).trans (Digits.base_le _)
      dsimp only [cells]
      split
      · exact h_digit _
      split
      · exact h_digit _
      split
      · rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
        exact Digits.base_le _
      · simp [(exp_pos _).le]
    unfold z
    rw [Function.extend_apply' cells r.z j hj]
    exact r.z_bound j
  let R : Record P t := {r with z, eval_g := free r cells, z_bound := hs}
  refine ⟨R,hl,?_⟩
  rw [map_sub,map_mul,map_mul,R.eval_entry,R.eval_entry]
  change eval z (aux P 0) * (t.a:ℤ) - eval z (aux P 1) * (t.b:ℤ) = 1
  rw [hu',hv',sub_eq_iff_eq_add',← Nat.cast_mul,← Nat.cast_mul,he]
  simp

end Spare

end ABCHeight.Shift.Setup
