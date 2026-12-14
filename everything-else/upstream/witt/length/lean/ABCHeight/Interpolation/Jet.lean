import ABCHeight.Interpolation.Pascal

/-!
# Grouping Taylor coefficients by the final variable

A tuple of length k is a sequence zero from index k on. The support
is explicit, and the indexing of the variables begins at zero.
-/

noncomputable section
namespace ABCHeight.Interpolation

open Finset
open scoped Classical

abbrev Tuple := ℕ → ℕ

def Stops (k : ℕ) (x : Tuple) : Prop := ∀ i ≥ k, x i = 0

def size (k : ℕ) (x : Tuple) : ℕ := ∑ i ∈ range k, x i

def wt (k : ℕ) (x : Tuple) : ℕ := ∑ i ∈ range k, (i+1) * x i

def cut (k : ℕ) (x : Tuple) : Tuple := fun i => if i < k then x i else 0

def put (k : ℕ) (x : Tuple) (b : ℕ) : Tuple := fun i => if i = k then b else x i

lemma cut_size (k : ℕ) (x : Tuple) : size k (cut k x) = size k x := by
  refine sum_congr rfl fun i hi => ?_
  exact ite_eq_left (mem_range.mp hi)

lemma put_weight (k : ℕ) (x : Tuple) (b : ℕ) :
    wt (k+1) (put k x b) = wt k x + (k+1)*b := by
  unfold wt
  rw [sum_range_succ, show put k x b k = b from ite_eq_left rfl]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [show put k x b i = x i from ite_eq_right (mem_range.mp hi).ne]

lemma put_stops {k : ℕ} {x : Tuple} (h : Stops k x) (b : ℕ) :
    Stops (k+1) (put k x b) := by
  intro i hi
  simp only [put, ite_eq_right (show i ≠ k by omega), h i (by omega)]

lemma cut_ext {k : ℕ} {x y : Tuple} (hx : Stops (k+1) x)
    (hy : Stops (k+1) y) (hc : cut k x = cut k y) (he : x k = y k) : x = y := by
  funext i
  rcases lt_trichotomy i k with h | h | h
  · simpa only [cut, ite_eq_left h] using congrFun hc i
  · exact h.symm ▸ he
  · rw [hx i h, hy i h]

variable {K : Type*} [CommRing K]

/-- Taylor coefficient at the all-ones vector for the polynomial given by s and c. -/
def jet (k : ℕ) (s : Finset Tuple) (c : Tuple → K) (d : Tuple) : K :=
  ∑ x ∈ s, c x * ∏ i ∈ range k, ((x i).choose (d i) : K)

def fiber (k : ℕ) (s : Finset Tuple) (y : Tuple) : Finset Tuple :=
  s.filter (fun x => cut k x = y)

def part (k : ℕ) (s : Finset Tuple) (c : Tuple → K) (b : ℕ) (y : Tuple) : K :=
  moment (fiber k s y) c (fun x => x k) b

def surviving (k : ℕ) (s : Finset Tuple) (c : Tuple → K) (b : ℕ) : Finset Tuple :=
  (s.image (cut k)).filter fun y => part k s c b y ≠ 0

theorem first_part (k : ℕ) (s : Finset Tuple) (c : Tuple → K)
    (hn : s.Nonempty) (hc : ∀ x ∈ s, c x ≠ 0)
    (hs : ∀ x ∈ s, Stops (k+1) x) :
    ∃ b, (surviving k s c b).Nonempty ∧
      ∀ j < b, ∀ y ∈ s.image (cut k), part k s c j y = 0 := by
  obtain ⟨x, hx, hmax⟩ := s.exists_max_image (fun x => x k) hn
  have hex : ∃ b, (surviving k s c b).Nonempty := by
    refine ⟨x k, cut k x, mem_filter.mpr ⟨mem_image_of_mem _ hx, ?_⟩⟩
    have hfx : x ∈ fiber k s (cut k x) := mem_filter.mpr ⟨hx, rfl⟩
    unfold part moment
    rw [sum_eq_single_of_mem x hfx]
    · simpa only [Nat.choose_self, Nat.cast_one, mul_one] using hc x hx
    · intro z hz hne
      obtain ⟨hzs, he⟩ := mem_filter.mp hz
      have hlt : z k < x k := lt_of_le_of_ne (hmax z hzs)
        (fun h => hne (cut_ext (hs z hzs) (hs x hx) he h))
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  intro j hj y hy
  by_contra h
  exact Nat.find_min hex hj ⟨y, mem_filter.mpr ⟨hy, h⟩⟩

theorem jet_put (k : ℕ) (s : Finset Tuple) (c : Tuple → K) (b : ℕ) (d : Tuple) :
    jet (k+1) s c (put k d b) =
      jet k (surviving k s c b) (part k s c b) d := by
  let t := s.image (cut k)
  have incl : ∀ i ∈ s, cut k i ∈ t := fun _ h => mem_image_of_mem _ h
  unfold jet
  rw [← sum_fiberwise_of_maps_to incl]
  have sub : surviving k s c b ⊆ t := filter_subset _ _
  rw [sum_subset sub (fun y hy hn => mul_eq_zero_of_left
      (by by_contra hp; exact hn (mem_filter.mpr ⟨hy, hp⟩)) _)]
  refine sum_congr rfl fun y _ => ?_
  unfold part moment
  rw [sum_mul]
  refine sum_congr rfl fun x hx => ?_
  have hxy := (mem_filter.mp hx).2
  rw [prod_range_succ, show put k d b k = b from ite_eq_left rfl]
  have heq : ∏ i ∈ range k, ((x i).choose (put k d b i) : K) =
      ∏ i ∈ range k, ((y i).choose (d i) : K) := by
    refine prod_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    rw [← hxy, cut, put, ite_eq_left h, ite_eq_right h.ne]
  rw [heq]
  ac_rfl

end ABCHeight.Interpolation
