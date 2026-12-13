import Iut.Abc.Classical
import Mathlib.Tactic
import Mathlib.NumberTheory.PythagoreanTriples

/-!
Square divisors of one norm, two simultaneous norms, and the radical
of just the two legs of a primitive right triangle.
-/

namespace TwoNorms
open UniqueFactorizationMonoid

def sumSq (u v : ℕ) := u^2+v^2
def pair (u v : ℕ) := sumSq u v * (u^2+2*v^2)

/-- Charge the full product of repeated prime powers to the two inputs. -/
def ExcessBound (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ u v : ℕ, 0 < u → 0 < v → u.Coprime v →
      (f u v : ℝ) ≤ C * (radical (u*v) : ℕ) * (sumSq u v : ℝ)^ε * (radical (f u v) : ℕ)

/-- A bound for the square root of every square divisor of f. -/
def SquareBound (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ u v h : ℕ, 0 < u → 0 < v → u.Coprime v → h^2 ∣ f u v →
      (h : ℝ) ≤ C * (radical (u*v) : ℕ) * (sumSq u v : ℝ)^ε

/-- Only the two legs occur in the radical. -/
def Legs : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ u v h : ℕ, 0 < u → 0 < v → u.Coprime v → sumSq u v = h^2 →
      (h : ℝ) ≤ C * (radical (u*v) : ℕ) * (sumSq u v : ℝ)^ε

theorem single_of_pair (h : SquareBound pair) : SquareBound sumSq := by
  intro ε he
  obtain ⟨C,hC,hb⟩ := h ε he
  exact ⟨C,hC,fun u v k hu hv hc hd => hb u v k hu hv hc (dvd_mul_of_dvd_left hd _)⟩

theorem legs_of_single (h : SquareBound sumSq) : Legs := by
  intro ε he
  obtain ⟨C,hC,hb⟩ := h ε he
  exact ⟨C,hC,fun u v k hu hv hc heq => hb u v k hu hv hc (dvd_of_eq heq.symm)⟩

private theorem radmul (a b : ℕ) : radical (a*b) ≤ radical a * radical b :=
  Nat.le_of_dvd (by positivity) radical_mul_dvd

/-- The factor left out of the radical pays for every square divisor. -/
theorem square_charge {m h : ℕ} (hm : 0 < m) (hh : h^2 ∣ m) :
    h * radical m ≤ m := by
  obtain ⟨b,rfl⟩ := hh
  have hn : h ≠ 0 := by intro e; simp [e] at hm
  have hb : b ≠ 0 := by intro e; simp [e] at hm
  calc
    _ ≤ h * (radical (h^2) * radical b) := Nat.mul_le_mul_left _ (radmul ..)
    _ = h * (radical h * radical b) := by rw [radical_pow _ (by decide : 2 ≠ 0)]
    _ ≤ h * (h * b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.radical_le_self_iff.mpr hn) (Nat.radical_le_self_iff.mpr hb))
    _ = _ := by ring

def product (u v : ℕ) := v^4*(u^2*(u^2+2*v^2))*(sumSq u v)^2

theorem support {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    radical (product u v) ≤ radical (u*v)*radical (pair u v) := by
  have hm : 0 < pair u v := by unfold pair sumSq; positivity
  have hd : product u v ∣ (u*v*pair u v)^4 := by
    refine ⟨u^2*(sumSq u v)^2*(u^2+2*v^2)^3, ?_⟩
    unfold product pair
    ring
  have hr := Nat.le_of_dvd (Nat.radical_pos _) (radical_dvd_radical hd (by positivity))
  rw [radical_pow _ (by decide : 4 ≠ 0)] at hr
  exact hr.trans (radmul ..)

theorem excess_pair_of_abc (h : Iut.ClassicalABC) : ExcessBound pair := by
  intro ε he
  let δ := ε/6
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C,hC⟩ := h δ hd
  let K := max C 1
  have hK : 0 < K := zero_lt_one.trans_le (le_max_right ..)
  refine ⟨2*K,by positivity,?_⟩
  intro u v hu hv hc
  have hF : 0 < sumSq u v := by unfold sumSq; positivity
  have hFr : 0 < (sumSq u v : ℝ) := by exact_mod_cast hF
  have heq : v^4+u^2*(u^2+2*v^2) = (sumSq u v)^2 := by unfold sumSq; ring
  have hcop : v.Coprime (u^2+2*v^2) := by
    rw [Nat.coprime_add_iff_left (show v ∣ 2*v^2 from dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _)]
    exact hc.symm.pow_right 2
  have hcop' : (v^4).Coprime (u^2*(u^2+2*v^2)) :=
    ((hc.symm.pow_right 2).mul_right hcop).pow_left 4
  let R := radical (product u v)
  have hR : 0 < (R : ℝ) := by exact_mod_cast Nat.radical_pos (product u v)
  have hab : (sumSq u v : ℝ)^2 ≤ K*(R : ℝ)^(1+δ) := by
    have H := hC _ _ _ (by positivity) (by positivity) hcop' heq
    rw [Nat.cast_pow] at H
    exact H.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  have hr6 : R ≤ (sumSq u v)^6 := by
    have hp : 0 < product u v := by unfold product; positivity
    calc
      _ ≤ product u v := Nat.radical_le_self_iff.mpr hp.ne'
      _ ≤ (sumSq u v)^2*(sumSq u v)^2*(sumSq u v)^2 := by
        unfold product
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
      _ = _ := by ring
  have hδ : (R : ℝ)^δ ≤ (sumSq u v : ℝ)^ε := by
    calc
      _ ≤ ((sumSq u v : ℝ)^6)^δ :=
        Real.rpow_le_rpow hR.le (by exact_mod_cast hr6) hd.le
      _ = _ := by
        rw [← Real.rpow_natCast (sumSq u v : ℝ) 6, ← Real.rpow_mul hFr.le]
        congr 1
        dsimp [δ]
        ring
  have hb : (R : ℝ) ≤ (radical (u*v) : ℕ) * ((radical (pair u v) : ℕ) : ℝ) := by
    exact_mod_cast support hu hv
  have hm : pair u v ≤ 2*(sumSq u v)^2 := by
    unfold pair
    calc
      _ ≤ sumSq u v * (2*sumSq u v) := by apply Nat.mul_le_mul_left; unfold sumSq; omega
      _ = _ := by ring
  calc
    (pair u v : ℝ) ≤ 2*(sumSq u v : ℝ)^2 := by exact_mod_cast hm
    _ ≤ 2*(K*(R : ℝ)^(1+δ)) := by gcongr
    _ = 2*K*R*(R : ℝ)^δ := by rw [Real.rpow_add hR, Real.rpow_one]; ring
    _ ≤ 2*K*((radical (u*v) : ℕ)*((radical (pair u v) : ℕ) : ℝ))*(sumSq u v : ℝ)^ε := by gcongr
    _ = _ := by ring

theorem single_excess_of_pair (h : ExcessBound pair) : ExcessBound sumSq := by
  intro ε he
  obtain ⟨C,hC,hb⟩ := h ε he
  refine ⟨C,hC,?_⟩
  intro u v hu hv hc
  have ht : 0 < u^2+2*v^2 := by positivity
  have hr : radical (pair u v) ≤ radical (sumSq u v)*(u^2+2*v^2) := by
    unfold pair
    exact (radmul ..).trans (Nat.mul_le_mul_left _ (Nat.radical_le_self_iff.mpr ht.ne'))
  have hr' : ((radical (pair u v) : ℕ) : ℝ) ≤ (radical (sumSq u v) : ℕ)*((u^2+2*v^2 : ℕ):ℝ) :=
    by exact_mod_cast hr
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < ((u^2+2*v^2 : ℕ):ℝ) by exact_mod_cast ht)
  rw [← Nat.cast_mul, mul_assoc]
  exact (hb u v hu hv hc).trans (mul_le_mul_of_nonneg_left hr' (by positivity))

theorem square_of_excess {f : ℕ → ℕ → ℕ} (h : ExcessBound f)
    (hp : ∀ u v, 0 < u → 0 < v → 0 < f u v) : SquareBound f := by
  intro ε he
  obtain ⟨C,hC,hb⟩ := h ε he
  refine ⟨C,hC,?_⟩
  intro u v z hu hv hc hz
  have H := square_charge (hp u v hu hv) hz
  apply le_of_mul_le_mul_right _
    (show (0:ℝ) < (radical (f u v) : ℕ) by exact_mod_cast Nat.radical_pos _)
  exact (show (z:ℝ)*(radical (f u v) : ℕ) ≤ (f u v:ℝ) by exact_mod_cast H).trans (hb u v hu hv hc)

theorem pair_of_abc (h : Iut.ClassicalABC) : SquareBound pair :=
  square_of_excess (excess_pair_of_abc h) (by intro u v hu hv; unfold pair sumSq; positivity)

/-- It suffices to test the orientation with odd first leg. -/
def OrderedLegs : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ u v h : ℕ, 0 < u → 0 < v → u.Coprime v → u % 2 = 1 → v % 2 = 0 →
      sumSq u v = h^2 →
      (h : ℝ) ≤ C * (radical (u*v) : ℕ) * (sumSq u v : ℝ)^ε

theorem ordered_of_legs (h : Legs) : OrderedLegs := by
  intro ε he
  obtain ⟨C,hC,hb⟩ := h ε he
  exact ⟨C,hC,fun u v k hu hv hc _ _ heq => hb u v k hu hv hc heq⟩

private def Data (a b c : ℕ) : Prop :=
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ x.Coprime y ∧ x % 2 = 1 ∧ y % 2 = 0 ∧
      sumSq x y = z^2 ∧ c^2 ≤ z ∧ z ≤ c^3 ∧ radical (x*y) ≤ 4*c*radical (a*b*c)

private theorem orderedTransfer (u v c : ℕ) (hu : 0 < u) (hv : 0 < v)
    (huv : u.Coprime v) (hs : u + v = c) (hodd : v % 2 = 1) : Data u v c := by
  let x := v * (c + u)
  let y := 2 * c * u
  let z := c^2 + u^2
  have hc : 0 < c := by omega
  have huc : u ≤ c := by omega
  have hcu : c.Coprime u := hs ▸ Nat.coprime_self_add_left.mpr huv.symm
  have hx : (x : ℤ) = (c : ℤ)^2 - (u : ℤ)^2 := by
    dsimp [x]
    rw [← hs]
    push_cast
    ring
  have hy : (y : ℤ) = 2 * (c : ℤ) * (u : ℤ) := by simp [y]
  have hz : (z : ℤ) = (c : ℤ)^2 + (u : ℤ)^2 := by simp [z]
  have hpar : ((c : ℤ) % 2 = 0 ∧ (u : ℤ) % 2 = 1) ∨
      ((c : ℤ) % 2 = 1 ∧ (u : ℤ) % 2 = 0) := by omega
  have hp := (@PythagoreanTriple.coprime_classification (x : ℤ) (y : ℤ) (z : ℤ)).2
    ⟨(c : ℤ), (u : ℤ), Or.inl ⟨hx, hy⟩, Or.inl hz, hcu, hpar⟩
  have heq : x^2 + y^2 = z^2 := by
    simp only [pow_two]
    exact_mod_cast hp.1.eq
  have hx1 : x % 2 = 1 := by
    unfold x
    rw [Nat.mul_mod,hodd,show (c+u)%2=1 by omega]
  have hy0 : y % 2 = 0 := by simp [y, Nat.mul_mod]
  refine ⟨x,y,z,by dsimp [x]; positivity,by dsimp [y]; positivity,
    hp.2,hx1,hy0,heq,Nat.le_add_right _ _,?_,?_⟩
  · have hh : u^2 ≤ c^2 := Nat.pow_le_pow_left huc _
    calc
      _ ≤ 2*c^2 := by dsimp [z]; omega
      _ ≤ c*c^2 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  · have hp' : 0 < 2*(c+u) := by positivity
    have hr : radical (2*(c+u)) ≤ 4*c := (Nat.radical_le_self_iff.mpr hp'.ne').trans (by omega)
    rw [show x*y = 2*(c+u)*(u*v*c) by dsimp [x,y]; ring]
    exact (radmul ..).trans (Nat.mul_le_mul_right _ hr)

private theorem transfer (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hs : a+b=c) : Data a b c := by
  by_cases h : b % 2 = 1
  · exact orderedTransfer a b c ha hb hab hs h
  · have hoa : a % 2 = 1 := by
      by_contra h'
      have hd := Nat.dvd_gcd (show 2 ∣ a by omega) (show 2 ∣ b by omega)
      rw [hab.gcd_eq_one] at hd
      omega
    simpa only [Data,Nat.mul_comm b a] using orderedTransfer b a c hb ha hab.symm
      ((Nat.add_comm b a).trans hs) hoa

/-- The extra factor c+u in the two-leg radical costs just one power of c. -/
theorem abc_of_ordered (test : OrderedLegs) : Iut.ClassicalABC := by
  intro ε he
  let δ := ε/(6*(1+ε))
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hex : (1-6*δ)*(1+ε) = 1 := by dsimp [δ]; field_simp; ring
  obtain ⟨K,hK,htest⟩ := test δ hd
  refine ⟨(4*K)^(1+ε),?_⟩
  intro a b c ha hb hab hc
  obtain ⟨u,v,z,hu,hv,huv,ho,hev,heq,hlo,hhi,hj⟩ := transfer a b c ha hb hab hc
  let R : ℝ := ((radical (a*b*c) : ℕ) : ℝ)
  have hR : 0 < R := by dsimp [R]; exact_mod_cast Nat.radical_pos _
  have hc' : 0 < (c:ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hj' : (radical (u*v) : ℕ) ≤ 4*(c:ℝ)*R := by dsimp [R]; exact_mod_cast hj
  have hf : sumSq u v ≤ c^6 := by
    rw [heq,show c^6=(c^3)^2 by ring]
    exact Nat.pow_le_pow_left hhi 2
  have hf' : (sumSq u v : ℝ)^δ ≤ (c:ℝ)^(6*δ) := by
    calc
      _ ≤ ((c:ℝ)^6)^δ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hf) hd.le
      _ = _ := by rw [Real.rpow_mul hc'.le]; norm_num
  have hbound : (c:ℝ)^(1-6*δ) ≤ 4*K*R := by
    apply le_of_mul_le_mul_right _ (show 0 < (c:ℝ)*(c:ℝ)^(6*δ) by positivity)
    calc
      (c:ℝ)^(1-6*δ)*((c:ℝ)*(c:ℝ)^(6*δ)) =
          (c:ℝ)*((c:ℝ)^(1-6*δ)*(c:ℝ)^(6*δ)) := by ring
      _ = (c:ℝ)^2 := by rw [← Real.rpow_add hc',sub_add_cancel,Real.rpow_one,pow_two]
      _ ≤ (z:ℝ) := by exact_mod_cast hlo
      _ ≤ K*(radical (u*v) : ℕ)*(sumSq u v : ℝ)^δ := htest u v z hu hv huv ho hev heq
      _ ≤ K*(4*(c:ℝ)*R)*(c:ℝ)^(6*δ) := by gcongr
      _ = _ := by ring
  have hup := Real.rpow_le_rpow (Real.rpow_nonneg hc'.le _) hbound (by positivity : 0 ≤ 1+ε)
  rw [← Real.rpow_mul hc'.le,hex,Real.rpow_one,Real.mul_rpow (by positivity) hR.le] at hup
  exact hup

theorem integerABC_iff_ordered : Iut.ClassicalABC ↔ OrderedLegs :=
  ⟨fun h => ordered_of_legs (legs_of_single (single_of_pair (pair_of_abc h))),abc_of_ordered⟩

theorem integerABC_iff_legs : Iut.ClassicalABC ↔ Legs :=
  ⟨fun h => legs_of_single (single_of_pair (pair_of_abc h)),
    fun h => abc_of_ordered (ordered_of_legs h)⟩

theorem integerABC_iff_single : Iut.ClassicalABC ↔ SquareBound sumSq :=
  ⟨fun h => single_of_pair (pair_of_abc h),
    fun h => integerABC_iff_legs.mpr (legs_of_single h)⟩

theorem integerABC_iff_pair : Iut.ClassicalABC ↔ SquareBound pair :=
  ⟨pair_of_abc,fun h => integerABC_iff_single.mpr (single_of_pair h)⟩

theorem integerABC_iff_single_excess : Iut.ClassicalABC ↔ ExcessBound sumSq :=
  ⟨fun h => single_excess_of_pair (excess_pair_of_abc h),
    fun h => integerABC_iff_single.mpr
      (square_of_excess h (by intro u v hu hv; unfold sumSq; positivity))⟩

theorem integerABC_iff_pair_excess : Iut.ClassicalABC ↔ ExcessBound pair :=
  ⟨excess_pair_of_abc,fun h => integerABC_iff_single_excess.mpr (single_excess_of_pair h)⟩

#print axioms integerABC_iff_single_excess
#print axioms integerABC_iff_pair_excess
#print axioms integerABC_iff_ordered
#print axioms integerABC_iff_legs
#print axioms integerABC_iff_single
#print axioms integerABC_iff_pair

end TwoNorms
