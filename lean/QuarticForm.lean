import PowerPairs
import Mathlib.Data.Int.NatAbs

namespace ABCFanout.QuarticForm
open UniqueFactorizationMonoid Iut

def form (u v : ℕ) := u*v*(u-v)*(u+v)*(u^2+v^2)
def intForm (u v : ℤ) := u*v*(u-v)*(u+v)*(u^2+v^2)
def cost (u v : ℕ) := (u-v)*(u^2+v^2)

theorem factor {u v : ℕ} (h : v≤u) :
    (u+v)*cost u v+v^4=u^4 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  simp [cost]
  ring

theorem no_loss {u v : ℕ} (hv : 0<v) (h : v<u) :
    let R := radical (u*v*(u+v))
    let S := radical (form u v)
    S ∣ R*radical (cost u v) ∧ (u+v)*S+v^4*R ≤ u^4*R := by
  have eq : form u v=u*v*(u+v)*cost u v := by unfold form cost; ring
  have div : radical (form u v) ∣ radical (u*v*(u+v))*radical (cost u v) :=
    eq ▸ radical_mul_dvd
  have cp : 0<cost u v := by
    have := Nat.sub_pos_of_lt h
    unfold cost; positivity
  have price := Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) cp)
    (div.trans (mul_dvd_mul (dvd_refl _) radical_dvd_self))
  refine ⟨div,?_⟩
  have e := congrArg (fun t => t*radical (u*v*(u+v))) (factor h.le)
  calc
    _ ≤ (u+v)*(radical (u*v*(u+v))*cost u v)+v^4*radical (u*v*(u+v)) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ price) _
    _ = _ := by linear_combination e

theorem radical_image {u v : ℕ} (hv : 0<v) (h : v<u) :
    radical (v^4*(u^4-v^4)*u^4)=radical (form u v) := by
  let q := u^4-v^4
  have up : 0<u := by omega
  have qp : 0<q := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left h (by decide : 4≠0))
  have eq : form u v=v*u*q := by
    have H := factor h.le
    have dq : q=(u+v)*cost u v := by dsimp [q]; omega
    rw [dq]; unfold form cost; ring
  rw [eq,show v^4*(u^4-v^4)*u^4=(v*u)^4*q by dsimp [q]; ring]
  apply radical_eq_iff_primeFactors_eq.mpr
  rw [primeFactors_mul_eq_union (pow_ne_zero _ (mul_ne_zero hv.ne' up.ne')) qp.ne',
    primeFactors_mul_eq_union (mul_ne_zero hv.ne' up.ne') qp.ne',primeFactors_pow _ (by decide : 4≠0)]

def FormABC : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ K : ℝ, ∀ u v : ℕ, 0<v → v<u → u.Coprime v →
    (u:ℝ)^4≤K*((radical (form u v):ℕ):ℝ)^(1+ε)

theorem classicalABC_iff_form : ClassicalABC ↔ FormABC := by
  constructor
  · intro h ε he
    obtain ⟨K,hK⟩ := h ε he
    refine ⟨K,fun u v hv lt cp => ?_⟩
    obtain ⟨a,b,c,e⟩ := PowerPairs.powered_primitive (m:=4) lt hv cp.symm (by decide)
    have z := hK _ _ _ a b c e
    simpa only [Nat.cast_pow,radical_image hv lt] using z
  · intro h
    apply PowerPairs.classicalABC_of_powered (m:=4) (by decide)
    intro ε he
    obtain ⟨K,hK⟩ := h ε he
    refine ⟨K,fun v u hv half cp => ?_⟩
    have lt : v<u := by omega
    simpa only [radical_image hv lt] using hK u v hv lt cp.symm

private theorem abs_form {u v : ℤ} (h : v.natAbs≤u.natAbs) :
    (intForm u v).natAbs=form u.natAbs v.natAbs := by
  have fourth (a : ℤ) : a^4 = ((a.natAbs^4:ℕ):ℤ) := by
    obtain k|k := Int.natAbs_eq a <;> conv_lhs => rw [k]
    all_goals (push_cast; ring)
  rw [show intForm u v=u*v*(u^4-v^4) by unfold intForm; ring,Int.natAbs_mul,Int.natAbs_mul,
    fourth u,fourth v,Int.natAbs_natCast_sub_natCast_of_ge (Nat.pow_le_pow_left h 4)]
  have fac := factor h
  have eq : u.natAbs^4-v.natAbs^4=(u.natAbs+v.natAbs)*cost u.natAbs v.natAbs := by omega
  rw [eq]; unfold cost form; ring

def SignedABC : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ K : ℝ, ∀ u v : ℤ, u≠0 → v≠0 → u.natAbs≠v.natAbs →
    u.natAbs.Coprime v.natAbs →
      ((max u.natAbs v.natAbs:ℕ):ℝ)^4 ≤ K*((radical (intForm u v).natAbs:ℕ):ℝ)^(1+ε)

theorem classicalABC_iff_signed : ClassicalABC ↔ SignedABC := by
  rw [classicalABC_iff_form]
  constructor
  · intro H ε he
    obtain ⟨K,hK⟩ := H ε he
    refine ⟨K,fun u v hu hv hn cp => ?_⟩
    rcases lt_or_gt_of_ne hn with lt|lt
    · have eq : (intForm u v).natAbs=(intForm v u).natAbs := by
        rw [show intForm u v= -intForm v u by unfold intForm; ring,Int.natAbs_neg]
      rw [eq,abs_form lt.le,max_eq_right lt.le]
      exact hK _ _ (Int.natAbs_pos.mpr hu) lt cp.symm
    · rw [abs_form lt.le,max_eq_left lt.le]
      exact hK _ _ (Int.natAbs_pos.mpr hv) lt cp
  · intro H ε he
    obtain ⟨K,hK⟩ := H ε he
    refine ⟨K,fun u v hv lt cp => ?_⟩
    have hu : 0<u := by omega
    have h := hK (u:ℤ) (v:ℤ) (by exact_mod_cast hu.ne') (by exact_mod_cast hv.ne')
      (by simpa using lt.ne') (by simpa using cp)
    rw [abs_form (by simpa using lt.le)] at h
    simpa [max_eq_left lt.le] using h

#print axioms classicalABC_iff_signed
/-- Product of all six distances between 0,v,u,u+v when 0<v<u. -/
def fourPoint (u v : ℕ) := v*u*(u+v)*(u-v)*u*v

theorem fourPoint_radical {u v : ℕ} :
    radical (fourPoint u v)=radical (v^2*(u^2-v^2)*u^2) := by
  rw [Nat.sq_sub_sq]
  unfold fourPoint
  congr 1
  ring

theorem fourPoint_no_loss {u v : ℕ} (hv : 0<v) (h : v<u) :
    let R := radical (u*v*(u+v))
    let S := radical (fourPoint u v)
    (u+v)*S+v^2*R ≤ u^2*R := by
  have up : 0<u := by omega
  have diff : 0<u-v := Nat.sub_pos_of_lt h
  have cp : 0<(u+v)*(u-v) := by positivity
  have eq : radical (fourPoint u v)=radical (u*v*((u+v)*(u-v))) := by
    unfold fourPoint
    rw [show v*u*(u+v)*(u-v)*u*v=(u*v)^2*((u+v)*(u-v)) by ring]
    apply radical_eq_iff_primeFactors_eq.mpr
    rw [primeFactors_mul_eq_union (pow_ne_zero _ (mul_ne_zero up.ne' hv.ne')) cp.ne',
      primeFactors_mul_eq_union (mul_ne_zero up.ne' hv.ne') cp.ne',primeFactors_pow _ (by decide : 2≠0)]
  have rad : radical (fourPoint u v) ≤ radical (u*v*(u+v))*(u-v) := by
    rw [eq,←mul_assoc]
    exact Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) diff)
      (radical_mul_dvd.trans (mul_dvd_mul (dvd_refl _) radical_dvd_self))
  have sub := Nat.sq_sub_sq u v
  have eq' : (u+v)*(u-v)+v^2=u^2 := by rw [←sub]; exact Nat.sub_add_cancel (Nat.pow_le_pow_left h.le 2)
  calc
    _ ≤ (u+v)*(radical (u*v*(u+v))*(u-v))+v^2*radical (u*v*(u+v)) := by gcongr
    _ = _ := by linear_combination radical (u*v*(u+v))*eq'

def FourPointABC : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ K : ℝ, ∀ u v : ℕ, 0<v → v<u → u.Coprime v →
    (u:ℝ)^2≤K*((radical (fourPoint u v):ℕ):ℝ)^(1+ε)

theorem classicalABC_iff_fourPoint : ClassicalABC ↔ FourPointABC := by
  constructor
  · intro h ε he
    obtain ⟨K,hK⟩ := h ε he
    refine ⟨K,fun u v hv lt cp => ?_⟩
    obtain ⟨a,b,c,e⟩ := PowerPairs.powered_primitive (m:=2) lt hv cp.symm (by decide)
    have z := hK _ _ _ a b c e
    simpa only [Nat.cast_pow,fourPoint_radical] using z
  · intro h
    apply PowerPairs.classicalABC_of_powered (m:=2) (by decide)
    intro ε he
    obtain ⟨K,hK⟩ := h ε he
    refine ⟨K,fun v u hv half cp => ?_⟩
    have lt : v<u := by omega
    simpa only [fourPoint_radical] using hK u v hv lt cp.symm

#print axioms fourPoint_no_loss
#print axioms classicalABC_iff_fourPoint
theorem integerABC_iff_signed : Iut.ClassicalABCInt ↔ SignedABC :=
  Iut.classicalABC_iff_int.symm.trans classicalABC_iff_signed

#print axioms integerABC_iff_signed
#print axioms no_loss
#print axioms classicalABC_iff_form
end ABCFanout.QuarticForm
