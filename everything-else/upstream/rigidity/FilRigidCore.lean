module

public import FilLeading
public import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.NatPrime
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
Two nodes, zero and p, and one nontrivial central translation force
the whole stabilizer in the integer mask group. No assumption that
the action factors through a fixed finite quotient is used.
-/

@[expose] public section
noncomputable section
namespace ABCHeight.Filiform.Rigidity

variable {s n p : ℕ} [NeZero s] {H : Subgroup (Mask s)}
  {g : Mask s} {v : Vec s} {x : ℤ}

omit [NeZero s] in
theorem multiple (f : ℤ → Mask s) (add : ∀ a b, f (a+b) = f a * f b)
    (hx : f x ∈ H) (k : ℤ) : f (x*k) ∈ H := by
  have zero : f 0 = 1 := by
    have := add 0 0
    rw [zero_add] at this
    exact mul_left_cancel (show f 0 * f 0 = f 0 * 1 from this.symm.trans (mul_one _).symm)
  have neg : f (-x) = (f x)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← add, neg_add_cancel, zero]
  induction k using Int.induction_on with
  | zero => rw [mul_zero,zero]; exact H.one_mem
  | succ k ih => rw [mul_add,mul_one,add];exact H.mul_mem ih hx
  | pred k ih =>
    rw [mul_sub,mul_one,sub_eq_add_neg,add,neg]
    exact H.mul_mem ih (H.inv_mem hx)

def core (s p : ℕ) [NeZero s] : Subgroup (Mask s) :=
  Subgroup.closure {A s p, B s p}

theorem first_core (s p : ℕ) [NeZero s] : A s p ∈ core s p :=
  Subgroup.subset_closure (by simp)

theorem second_core (s p : ℕ) [NeZero s] : B s p ∈ core s p :=
  Subgroup.subset_closure (by simp)

theorem core_le (ha : A s p ∈ H) (hb : B s p ∈ H) : core s p ≤ H := by
  apply (Subgroup.closure_le _).mpr
  intro g h
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with rfl|rfl
  · exact ha
  · exact hb

omit [NeZero s] in
theorem factor (g : Mask s) : g = vector g.col * B s g.z := by
  apply Mask.ext <;> simp [vector,B]

omit [NeZero s] in
theorem bend_mem (hg : g ∈ H) (hv : vector v ∈ H) : vector (bend g.z v) ∈ H := by
  have h : vector (bend g.z v) = g * vector v * g⁻¹ * (vector v)⁻¹ := by
    apply Mask.ext
    · simp [vector,bend,← shift_add]
      abel
    · simp [vector]
  rw [h]
  exact H.mul_mem (H.mul_mem (H.mul_mem hg hv) (H.inv_mem hg)) (H.inv_mem hv)

omit [NeZero s] in
theorem iterate_mem (hg : g ∈ H) (hv : vector v ∈ H) (hl : Lead n x v) (m : ℕ) :
    ∃ w, vector w ∈ H ∧ Lead (n+m) (g.z^m*x) w := by
  induction m with
  | zero => simpa using (show ∃ w, vector w ∈ H ∧ Lead n x w from ⟨_,hv,hl⟩)
  | succ m ih =>
    obtain ⟨w, hw, hw'⟩ := ih
    rw [pow_succ', mul_assoc]
    exact ⟨_, bend_mem hg hw, hw'.bend g.z⟩

theorem reach_top (hg : g ∈ H) (hv : vector v ∈ H) (hl : Lead n x v) (hn : n < s) :
    center s (g.z^(s-1-n)*x) ∈ H := by
  obtain ⟨w, hw, hl'⟩ := iterate_mem hg hv hl (s-1-n)
  rw [show n+(s-1-n)=s-1 by omega] at hl'
  have e : w = spike (top s) (g.z^(s-1-n)*x) := by
    funext j
    rw [spike]
    split
    · rename_i h
      exact hl'.val j (congrArg Fin.val h.symm)
    · rename_i h
      exact hl'.low j (by
        have hne : s-1 ≠ j.val := fun e => h (Fin.ext e)
        omega)
  rw [center,← e]
  exact hw

theorem center_power (ha : A s p ∈ H) (hb : B s p ∈ H) :
    center s ((p:ℤ)^s) ∈ H := by
  have h := reach_top hb (v:=spike 0 (p:ℤ)) ha Lead.first (NeZero.pos s)
  change center s ((p:ℤ)^(s-1-0)*p) ∈ H at h
  rwa [Nat.sub_zero,← pow_succ,Nat.sub_add_cancel (NeZero.pos s)] at h

theorem center_div (hp : p.Prime) (ha : A s p ∈ H) (hb : B s p ∈ H)
    (hn : center s ((p:ℤ)^(s-1)) ∉ H) (h : center s x ∈ H) : (p:ℤ)^s ∣ x := by
  have hg : center s ((Int.gcd x ((p:ℤ)^s) : ℕ) : ℤ) ∈ H := by
    rw [Int.gcd_eq_gcd_ab, center_add]
    exact H.mul_mem (multiple (center s) center_add h _)
      (multiple (center s) center_add (center_power ha hb) _)
  have hd : Int.gcd x ((p:ℤ)^s) ∣ p^s := by
    rw [Int.gcd_def, Int.natAbs_pow, Int.natAbs_natCast]
    exact Nat.gcd_dvd_right _ _
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow hp).mp hd
  by_cases hs : i = s
  · rw [← Nat.cast_pow,Int.natCast_dvd,← hs,← he,Int.gcd_def]
    exact Nat.gcd_dvd_left _ _
  · rw [he,Nat.cast_pow] at hg
    have hx := multiple (center s) center_add hg ((p:ℤ)^(s-1-i))
    rw [← pow_add,show i+(s-1-i)=s-1 by omega] at hx
    exact (hn hx).elim

theorem scalar_div (hs : 2 ≤ s) (hp : p.Prime) (ha : A s p ∈ H)
    (hd : ∀ z, center s z ∈ H → (p:ℤ)^s ∣ z) (hg : g ∈ H) : (p:ℤ) ∣ g.z := by
  have h := hd _ (reach_top hg (v:=spike 0 (p:ℤ)) ha Lead.first (NeZero.pos s))
  have pz : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h2 : (p:ℤ)^2 ∣ g.z^(s-1) * p := (pow_dvd_pow _ hs).trans h
  rw [pow_two] at h2
  have h3 := (mul_dvd_mul_iff_right pz).mp h2
  exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h3

theorem leading_div (hp : p.Prime) (hb : B s p ∈ H)
    (hd : ∀ z, center s z ∈ H → (p:ℤ)^s ∣ z)
    (hv : vector v ∈ H) (hl : Lead n x v) (hn : n < s) :
    (p:ℤ)^(n+1) ∣ x := by
  have h := hd _ (reach_top hb hv hl hn)
  change (p:ℤ)^s ∣ (p:ℤ)^(s-1-n) * x at h
  have pz : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  apply (mul_dvd_mul_iff_left (pow_ne_zero (s-1-n) pz)).mp
  rwa [← pow_add,show s-1-n+(n+1)=s by omega]

end ABCHeight.Filiform.Rigidity
