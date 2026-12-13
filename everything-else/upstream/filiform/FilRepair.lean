module

public import FilReduction
public import FilWords

/-!
Repairing a congruence by elementary letters that are individually
divisible by the replacement prime. The j-fold commutator with B(ℓ)
produces a leading coefficient ℓ^j and is divisible by ℓ^j in every
coordinate. This keeps the residual divisible by ℓ^s at every stage.
-/

@[expose] public section
noncomputable section
namespace ABCHeight.Filiform
open Real
open scoped Pointwise
open OAI.NumberTheory.ABC.Transport (wordLength)

variable {s n ℓ : ℕ} {d t : ℤ} {v w : Vec s} {U K W : ℝ}

def DivVec (d : ℤ) (v : Vec s) : Prop := ∀ i, d ∣ v i

theorem DivVec.sub (hv : DivVec d v) (hw : DivVec d w) : DivVec d (v-w) :=
  fun i => dvd_sub (hv i) (hw i)

theorem DivVec.bend (hv : DivVec d v) (hp : ℓ.Prime) (hs : s < ℓ) :
    DivVec (ℓ*d) (Filiform.bend ℓ v) := by
  intro i
  rw [bend_sum, Finset.sum_apply]
  apply Finset.dvd_sum
  intro j hj
  rw [Pi.smul_apply, zsmul_eq_mul, Int.cast_id, descend_apply]
  apply mul_dvd_mul
  · have hh : ((ℓ:ℤ) : ZMod (ℓ^1)) = ((0:ℤ) : ZMod (ℓ^1)) := by
      rw [Int.cast_zero, ZMod.intCast_zmod_eq_zero_iff_dvd, pow_one]
    have hc := choose_congr hh hp (lt_of_le_of_lt (Nat.succ_le_of_lt (Finset.mem_range.mp hj)) hs)
    rwa [Ring.choose_zero_succ, Int.cast_zero, ZMod.intCast_zmod_eq_zero_iff_dvd, pow_one] at hc
  · split
    · exact hv _
    · exact dvd_zero _

variable [NeZero s]

theorem repair_unit (hp : ℓ.Prime) (hs : s < ℓ)
    (hu : 0 ≤ U) (hl : (ℓ:ℝ) ≤ exp U) (hw : U ≤ W)
    (hd : d ∣ t) (hd' : (ℓ:ℤ) ∣ d) (hk : K ≤ W) (ht : |(t:ℝ)| ≤ exp K) (n : ℕ) :
    ∃ v : Vec s, Lead n ((ℓ:ℤ)^n * t) v ∧ DivVec ((ℓ:ℤ)^n*d) v ∧
        Size U (K+n*((s:ℝ)^2+s)) v ∧
        vector v ∈ letters s ℓ W W ^ ((8:ℕ)^n) := by
  induction n with
  | zero =>
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero, pow_one]
    refine ⟨spike 0 t, Lead.first, ?_, (Size.first ht U).mono (by linarith),
      Or.inl ⟨t,hd'.trans hd,ht.trans (exp_le_exp.mpr hk),rfl⟩⟩
    intro i
    rw [spike]
    split
    · exact hd
    · exact dvd_zero _
  | succ n ih =>
    obtain ⟨v,hv1,hv2,hv3,hv4⟩ := ih
    rw [pow_succ' (ℓ:ℤ), mul_assoc, mul_assoc]
    have hl' : |((ℓ:ℤ):ℝ)| ≤ exp U := by
      rwa [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
    refine ⟨bend ℓ v, hv1.bend _, hv2.bend hp hs, ?_, ?_⟩
    · refine (hv3.bend hl' hu le_rfl (le_of_eq (add_zero _).symm)).mono ?_
      rw [Nat.cast_succ]; linarith
    · have h := bend_cost (dvd_refl (ℓ:ℤ)) (hl'.trans (exp_le_exp.mpr hw)) (by positivity) hv4
      exact Set.pow_subset_pow_right one_letters (by rw [pow_succ]; omega) h

def repairUnit (s : ℕ) (U : ℝ) : ℝ := s*U+s*((s:ℝ)^2+s)+1

def repairMax (s : ℕ) (U : ℝ) : ℝ := s*U+s*repairUnit s U

theorem repair_word (hp : ℓ.Prime) (hs : s < ℓ) {a : Mask s}
    (hu : 0 ≤ U) (hl : (ℓ:ℝ) ≤ exp U) (hw : repairMax s U ≤ W)
    (hdiv : ∀ i, (ℓ:ℤ)^s ∣ entry a i) (hsize : Size U 0 a.col)
    (hz : |(a.z:ℝ)| ≤ exp U) :
    a ∈ letters s ℓ W W ^ wordLength s := by
  have sp := NeZero.pos s
  have sp' : 1 ≤ (s:ℝ) := by exact_mod_cast sp
  have hr : 0 ≤ repairUnit s U := by unfold repairUnit; positivity
  have huw : U ≤ W := by
    refine le_trans ?_ hw
    unfold repairMax
    exact (le_mul_of_one_le_left hu sp').trans (le_add_of_nonneg_right (by positivity))
  refine eliminate (T:=U) (E:=repairUnit s U) (DivVec ((ℓ:ℤ)^s))
    (fun i => hdiv (some i)) hsize
    ((dvd_pow_self _ sp.ne').trans (hdiv none)) (hz.trans (exp_le_exp.mpr huw)) ?_
  intro j v hv ha hb
  have hj : (j.val:ℝ)+1 ≤ s := by exact_mod_cast j.isLt
  have hj' : (j.val:ℝ) ≤ s := by linarith
  obtain ⟨b,hb'⟩ := hv j
  let d := (ℓ:ℤ)^(s-j.val)
  let t := d*b
  have ht : (ℓ:ℤ)^j.val * d = (ℓ:ℤ)^s := by
    unfold d
    rw [← pow_add,Nat.add_sub_of_le j.isLt.le]
  have he : v j = (ℓ:ℤ)^j.val*t := by rw [show t = d*b from rfl,← mul_assoc,ht,hb']
  let K := s*U+j.val*repairUnit s U
  have hK : K ≤ W := by
    refine le_trans ?_ hw
    unfold K repairMax
    gcongr
  have hb'' : |(t:ℝ)| ≤ exp K := by
    have h := hb j
    rw [he, Int.cast_mul, Int.cast_pow, Int.cast_natCast, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (ℓ:ℝ)^j.val)] at h
    have hh : 1 ≤ (ℓ:ℝ)^j.val := one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
    exact (le_mul_of_one_le_left (abs_nonneg _) hh).trans (h.trans
      (exp_le_exp.mpr (by unfold K; gcongr)))
  obtain ⟨w,hw1,hw2,hw3,hw4⟩ := repair_unit (s:=s) hp hs hu hl huw
    (show d ∣ t from dvd_mul_right ..) (dvd_pow_self _ (by have := j.isLt; omega)) hK hb'' j.val
  rw [← he] at hw1
  rw [ht] at hw2
  refine ⟨w,hw1,hv.sub hw2,?_,hw4⟩
  have hv' : Size U (K+j.val*((s:ℝ)^2+s)) v := by
    apply hb.mono
    unfold K
    have hh : 0 ≤ (j.val:ℝ)*(s^2+s : ℝ) := by positivity
    linarith only [hh,mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) hu]
  refine (hv'.sub hw3).mono ?_
  unfold K
  linarith only [mul_le_mul_of_nonneg_right hj' (by positivity : 0 ≤ (s:ℝ)^2+s),
    show repairUnit s U = s*U+s*((s:ℝ)^2+s)+1 from rfl]

end ABCHeight.Filiform
