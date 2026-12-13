import Mathlib.Tactic
import Mathlib.Data.Set.Card
import Mathlib.Data.Fin.Tuple.Basic

/-!
The double count for squares and the formula for the number of ordered
digit lists in base 29. The arithmetic grid theorem and the passage to
an asymptotic count of integral powers are written arguments in the notes.
-/

namespace SparseCounts

/-- Each vertex and each edge accounts for a separate term. The usual
degree lower bound at every vertex now gives the triangular number.
Equality forces exactly d+1 vertices and no unused terms. -/
theorem triangle {d v e m : ℕ} (hv : d + 1 ≤ v) (he : d * v ≤ 2 * e)
    (hm : v + e ≤ m) :
    (d+1)*(d+2) ≤ 2*m ∧
    ((d+1)*(d+2) = 2*m → v = d+1 ∧ v+e = m ∧ 2*e = d*v) := by
  have hd := Nat.mul_le_mul_right (d+2) hv
  constructor
  · nlinarith
  intro h
  have hv' : v = d+1 := by
    by_contra hn
    have := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hv (Ne.symm hn))
      (show 0 < d+2 by omega)
    nlinarith
  subst v
  constructor
  · rfl
  constructor <;> nlinarith

/-- A positive integer represented by a single digit of the given base. -/
def Single (q x : ℕ) : Prop := ∃ a e : ℕ, 0 < a ∧ a < q ∧ x = a*q^e

def Lists (q r : ℕ) : Set (Fin r → ℕ) :=
  {a | (∀ i, 0 < a i ∧ a i < q ∧ Single q (a i ^ 2)) ∧
       ∀ i j, i ≠ j → Single q (2*a i*a j)}

theorem single_unit {x q : ℕ} (hx : 0 < x) (h : ¬ q ∣ x) :
    Single q x ↔ x < q := by
  constructor
  · rintro ⟨a, _|e, _, ha, rfl⟩
    · simpa using ha
    exact (h (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _)).elim
  exact fun hq => ⟨x, 0, hx, hq, by simp⟩

private theorem nd {a : ℕ} (h : 0 < a) (h' : a < 29) : ¬ 29 ∣ a :=
  fun hd => (not_le_of_gt h') (Nat.le_of_dvd h hd)

private theorem nd_mul {a b : ℕ} (ha : ¬ 29 ∣ a) (hb : ¬ 29 ∣ b) : ¬ 29 ∣ a*b := by
  rw [(show Nat.Prime 29 by decide).dvd_mul]
  exact not_or.mpr ⟨ha,hb⟩

theorem lists29_iff {n : ℕ} {a : Fin n → ℕ} :
    a ∈ Lists 29 n ↔ (∀ i, 0 < a i ∧ a i ≤ 5) ∧
      ∀ i j, i ≠ j → a i*a j ≤ 14 := by
  constructor
  · rintro ⟨hs,hp⟩
    constructor
    · intro i
      obtain ⟨h,h',h''⟩ := hs i
      have hh := nd h h'
      rw [sq, single_unit (by positivity) (nd_mul hh hh)] at h''
      exact ⟨h,by nlinarith⟩
    intro i j hn
    obtain ⟨hi,hi',_⟩ := hs i
    obtain ⟨hj,hj',_⟩ := hs j
    have h := hp i j hn
    rw [single_unit (by positivity) (nd_mul (nd_mul (by decide)
      (nd hi hi')) (nd hj hj')), mul_assoc] at h
    omega
  rintro ⟨hs,hp⟩
  constructor
  · intro i
    obtain ⟨h,h'⟩ := hs i
    have hh := nd h (by omega)
    refine ⟨h, by omega, ?_⟩
    rw [sq,single_unit (by positivity) (nd_mul hh hh)]
    nlinarith
  intro i j hn
  obtain ⟨hi,hi'⟩ := hs i
  obtain ⟨hj,hj'⟩ := hs j
  rw [single_unit (by positivity) (nd_mul (nd_mul (by decide)
    (nd hi (by omega))) (nd hj (by omega))), mul_assoc]
  have := hp i j hn
  omega

def small (n b : ℕ) : Set (Fin n → ℕ) :=
  {a | ∀ i, 0 < a i ∧ a i ≤ b}

def exceptional (n b t : ℕ) : Set (Fin (n+1) → ℕ) :=
  {a | ∃ i, a i = t ∧ ∀ j, j ≠ i → 0 < a j ∧ a j ≤ b}

private def plain {n b : ℕ} (a : Fin n → Fin b) (i : Fin n) : ℕ := (a i).val+1

private def mark {n b : ℕ} (t : ℕ) (u : Fin (n+1) × (Fin n → Fin b)) :
    Fin (n+1) → ℕ :=
  Fin.insertNth (α := fun _ => ℕ) u.1 t (plain u.2)

private theorem plain_injective {n b : ℕ} :
    Function.Injective (@plain n b) := by
  intro a c h
  funext i
  exact Fin.ext (Nat.succ.inj (congrFun h i))

private theorem plain_range (n b : ℕ) :
    small n b = Set.range (@plain n b) := by
  ext a
  constructor
  · intro h
    refine ⟨fun i => ⟨a i-1, ?_⟩, ?_⟩
    · have := h i
      omega
    funext i
    exact Nat.sub_add_cancel (h i).1
  rintro ⟨u,rfl⟩ i
  exact ⟨Nat.succ_pos _,(u i).isLt⟩

private theorem mark_injective {n b t : ℕ} (h : b < t) :
    Function.Injective (@mark n b t) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  change Fin.insertNth (α := fun _ => ℕ) i t (plain u) =
    Fin.insertNth (α := fun _ => ℕ) j t (plain v) at he
  have hij : i = j := by
    obtain (hij | ⟨l,hl⟩) := j.eq_self_or_eq_succAbove i
    · exact hij
    have hh := congrFun he i
    rw [Fin.insertNth_apply_same, hl, Fin.insertNth_apply_succAbove] at hh
    change t = (v l).val + 1 at hh
    omega
  subst j
  have hv := plain_injective (Fin.insertNth_inj.mp he).2
  rw [hv]

private theorem mark_range (n b t : ℕ) :
    exceptional n b t = Set.range (@mark n b t) := by
  ext a
  constructor
  · rintro ⟨i,hi,hu⟩
    have hh : i.removeNth a ∈ small n b :=
      fun j => hu (i.succAbove j) (i.succAbove_ne j)
    rw [plain_range] at hh
    obtain ⟨u,he⟩ := hh
    exact ⟨(i,u), Fin.insertNth_eq_iff.mpr ⟨hi.symm,he⟩⟩
  rintro ⟨⟨i,u⟩,rfl⟩
  refine ⟨i,Fin.insertNth_apply_same (α := fun _ => ℕ) i t (plain u),?_⟩
  intro j hj
  obtain (h | ⟨l,hl⟩) := i.eq_self_or_eq_succAbove j
  · exact (hj h).elim
  rw [hl]
  change 0 < i.insertNth (α := fun _ => ℕ) t (plain u) (i.succAbove l) ∧
    i.insertNth (α := fun _ => ℕ) t (plain u) (i.succAbove l) ≤ b
  rw [Fin.insertNth_apply_succAbove]
  exact ⟨Nat.succ_pos _, (u l).isLt⟩

theorem small_count (n b : ℕ) : (small n b).ncard = b^n := by
  rw [plain_range, Set.ncard_range_of_injective plain_injective]
  simp [Nat.card_eq_fintype_card]

theorem exceptional_count (n b t : ℕ) (h : b < t) :
    (exceptional n b t).ncard = (n+1)*b^n := by
  rw [mark_range, Set.ncard_range_of_injective (mark_injective h)]
  simp [Nat.card_eq_fintype_card]

/-- The three possible families of ordered lists. -/
theorem partition29 (n : ℕ) :
    Lists 29 (n+1) = small (n+1) 3 ∪ exceptional n 3 4 ∪ exceptional n 2 5 := by
  ext a
  rw [lists29_iff]
  constructor
  · rintro ⟨hs,hp⟩
    by_cases h5 : ∃ i, a i = 5
    · obtain ⟨i,hi⟩ := h5
      refine Or.inr ⟨i,hi,fun j hn => ⟨(hs j).1,?_⟩⟩
      have hh := hp j i hn
      rw [hi] at hh
      omega
    by_cases h4 : ∃ i, a i = 4
    · obtain ⟨i,hi⟩ := h4
      refine Or.inl (Or.inr ⟨i,hi,fun j hn => ⟨(hs j).1,?_⟩⟩)
      have hh := hp j i hn
      rw [hi] at hh
      omega
    left
    left
    intro i
    have := hs i
    have := not_exists.mp h4 i
    have := not_exists.mp h5 i
    omega
  have special (b t : ℕ) (hb : b ≤ 3) (ht : 0 < t) (ht' : t ≤ 5)
      (hp : b*t ≤ 14) (ha : a ∈ exceptional n b t) :
      (∀ i, 0 < a i ∧ a i ≤ 5) ∧ ∀ i j, i ≠ j → a i*a j ≤ 14 := by
    obtain ⟨l,hl,hr⟩ := ha
    constructor
    · intro i
      by_cases hi : i = l
      · rw [hi,hl]
        exact ⟨ht,ht'⟩
      exact ⟨(hr i hi).1,(hr i hi).2.trans (by omega)⟩
    intro i j hne
    by_cases hi : i = l
    · subst i
      rw [hl,mul_comm]
      exact (Nat.mul_le_mul_right _ (hr j (Ne.symm hne)).2).trans hp
    by_cases hj : j = l
    · rw [hj,hl]
      exact (Nat.mul_le_mul_right _ (hr i hi).2).trans hp
    exact (Nat.mul_le_mul ((hr i hi).2.trans hb) ((hr j hj).2.trans hb)).trans (by decide)
  rintro ((hs|hs)|hs)
  · refine ⟨fun i => ⟨(hs i).1, (hs i).2.trans (by decide)⟩,fun i j _ => ?_⟩
    exact (Nat.mul_le_mul (hs i).2 (hs j).2).trans (by decide)
  · exact special 3 4 (by decide) (by decide) (by decide) (by decide) hs
  exact special 2 5 (by decide) (by decide) (by decide) (by decide) hs

/-- Equation (3) for every nonempty length. -/
theorem count29 (n : ℕ) :
    (Lists 29 (n+1)).ncard = 3^(n+1) + (n+1)*3^n + (n+1)*2^n := by
  have fs : (small (n+1) 3).Finite := by
    rw [plain_range]
    exact Set.finite_range _
  have fe (b t : ℕ) : (exceptional n b t).Finite := by
    rw [mark_range]
    exact Set.finite_range _
  have d₁ : Disjoint (small (n+1) 3) (exceptional n 3 4) := by
    rw [Set.disjoint_left]
    rintro a h ⟨i,hi,_⟩
    have := (h i).2
    omega
  have d₂ : Disjoint (small (n+1) 3 ∪ exceptional n 3 4) (exceptional n 2 5) := by
    rw [Set.disjoint_left]
    rintro a (h|⟨j,hj,h⟩) ⟨i,hi,_⟩
    · have := (h i).2
      omega
    by_cases he : i = j
    · subst j
      omega
    have := (h i he).2
    omega
  rw [partition29, Set.ncard_union_eq d₂ (fs.union (fe 3 4)) (fe 2 5),
    Set.ncard_union_eq d₁ fs (fe 3 4), small_count, exceptional_count _ _ _ (by decide),
    exceptional_count _ _ _ (by decide)]

theorem units29 (n : ℕ) :
    {a ∈ Lists 29 (n+1) | a 0 ^ 2 < 29} = Lists 29 (n+1) := by
  ext a
  exact ⟨fun h => h.1, fun h => ⟨h,by
    have := (lists29_iff.mp h).1 0
    nlinarith⟩⟩

end SparseCounts
