import UniformLength

/-!
# Replacing the uniform error by a finite table

The table gives one upper bound for each low-rank weight. A second,
independent bound on the section degree may take over. Each row is
checked at the maximum possible value of the previous average.
-/

noncomputable section

open Real

namespace ABCHeight.Descent

variable {F : ℕ → ℝ → Prop} {S d T R U : ℕ → ℝ} {n base : ℕ}
    {f D B Ω A E ε b κ z : ℝ}

/-- The factor on the previous average is nonnegative, so both the
independent bound and the energy estimate may be used. -/
theorem next_bound {x s r u t y : ℝ} (hx : 0 < x)
    (hs : s ≤ r) (hu : y ≤ u) (ht : x * (y - s) ≤ 2*t) :
    y ≤ min u (r+2*t/x) ∧
    s+(y-s)/(x+1) ≤ r+(min u (r+2*t/x)-r)/(x+1) := by
  have he : y-s ≤ 2*t/x := (le_div_iff₀ hx).mpr (by linarith)
  have hc : y ≤ min u (r+2*t/x) := le_min hu (by linarith)
  refine ⟨hc, ?_⟩
  have hh := mul_le_mul_of_nonneg_right hs hx.le
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < x+1)).mp
  rw [add_mul, add_mul, div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)]
  linarith only [hc, hh]

def bound (U T R : ℕ → ℝ) (i : ℕ) := min (U i) (R i + 2*T i/i)

structure Table (F : ℕ → ℝ → Prop) (T U R : ℕ → ℝ) (base : ℕ)
    (A E b z : ℝ) : Prop where
  positive : 2 ≤ base
  input : b ≤ R 2
  small : ∀ i ≤ base, ∀ L, F i L → L ≤ T i
  line : ∀ i ≤ base, T i ≤ A*i + E
  exclude : ∀ i, 2 ≤ i → i ≤ base → bound U T R i < 100
  next : ∀ i, 2 ≤ i → i ≤ base →
    R i + (bound U T R i - R i) / ((i:ℝ)+1) ≤ R (i+1)
  output : R (base+1) ≤ z

theorem Table.window (q : Table F T U R base A E b z) (H : Energy F S d n b ε)
    (hu : ∀ i, 2 ≤ i → i ≤ n → i ≤ base → d (i+1) ≤ U i) :
    ∀ i, 2 ≤ i → i ≤ n → i ≤ base+1 → S i ≤ R i := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact fun _ _ => H.start.trans q.input
  | succ i hi ih =>
    intro hin hib
    have hc : i ≤ base := by omega
    obtain ⟨L, hl, hL⟩ := H.cost i hi (by omega)
    have ht := hL.trans (mul_le_mul_of_nonneg_left (q.small i hc L hl) (by norm_num))
    have hj := next_bound (by exact_mod_cast (show 0 < i by omega))
      (ih (by omega) (by omega)) (hu i hi (by omega) hc) ht
    exact (H.update i hi (by omega)).trans (hj.2.trans (q.next i hi hc))

theorem Table.long (q : Table F T U R base A E b z) (H : Energy F S d n b ε)
    (hu : ∀ i, 2 ≤ i → i ≤ n → i ≤ base → d (i+1) ≤ U i)
    (hn : 2 ≤ n) (he : 0 < ε) (hs : ε < 1/100) : base < n := by
  by_contra! h
  obtain ⟨L, hl, hL⟩ := H.cost n hn le_rfl
  have ht := hL.trans (mul_le_mul_of_nonneg_left (q.small n h L hl) (by norm_num))
  have hj := next_bound (by exact_mod_cast (show 0 < n by omega))
    (q.window H hu n hn le_rfl (by omega)) (hu n hn le_rfl h) ht
  have hlt : d (n+1) < 100 := hj.1.trans_lt (q.exclude n hn h)
  rw [H.last] at hlt
  linarith only [(div_lt_iff₀ he).mp hlt, hs]

theorem Table.length (q : Table F T U R base A E b z) (H : Energy F S d n b ε)
    (hu : ∀ i, 2 ≤ i → i ≤ n → i ≤ base → d (i+1) ≤ U i)
    (hn : 2 ≤ n) (he : 0 < ε) (hs : ε < 1/100)
    (p : Parameters base f D B Ω A E) (ha : 0 < A)
    (step : ∀ i > base, PrefixStep F i base f D B Ω)
    (hk : z ≤ ceiling A κ (base+1)) :
    1/(2*A*ε) + κ ≤ log ((n:ℝ)+1) := by
  have hl := q.long H hu hn he hs
  have hb := q.positive
  have hw := q.window H hu (base+1) (by omega) hl le_rfl
  have hu' (i : ℕ) (hi : base+1 ≤ i) (hin : i ≤ n) : d (i+1) ≤ S i + 2*A := by
    obtain ⟨L, hL, hh⟩ := H.cost i (by omega) hin
    have hg := degree_bound (F := F) p
      (fun j hj _ h => (q.small j hj _ h).trans (q.line j hj)) step i L hL
    rw [slack, ite_eq_right (not_le_of_gt hi)] at hg
    apply (mul_le_mul_iff_left₀ (by exact_mod_cast (show 0 < i by omega) : (0:ℝ) < i)).mp
    linarith only [hh, hg]
  have hk' : z ≤ ceiling A κ ((base+1:ℕ):ℝ) := by simpa only [Nat.cast_succ] using hk
  exact offset ha hk' hl he H.last (hw.trans q.output) hu'
    (fun i hi hin => H.update i (by omega) hin)

end ABCHeight.Descent
