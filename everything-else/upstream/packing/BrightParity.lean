import BrightScale
/-! Remove the normalizing denominators with two row weights per polynomial. -/
noncomputable section
namespace BrightABC.Compress
variable {I W J : Type} [Fintype I] (w : Weight) (z : W → I → ℝ)

def dotCol (u : W → I → ℝ) (y : W) : W → ℝ := fun x => ∑ i, u x i * u y i
def normSq (u : W → I → ℝ) : W → ℝ := fun x => ∑ i, u x i ^ 2
def evaluate (u : W → I → ℝ) (P : Polynomial ℝ) (y : W) : W → ℝ :=
  fun x => P.eval (dotCol u y x / Real.sqrt (normSq u x * normSq u y))

variable {u : W → I → ℝ} {a : ℝ}

lemma dotCol_mem (hu : ∀ i, (fun x => u x i) ∈ space w z a) (y : W) :
    dotCol u y ∈ space w z a := by
  rw [show dotCol u y = ∑ i : I, (u y i) • (fun x => u x i) by
        ext x
        simp [dotCol, Finset.sum_apply, mul_comm]]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hu i)

lemma normSq_mem (hu : ∀ i, (fun x => u x i) ∈ space w z a) (ha : 0 ≤ a) :
    normSq u ∈ space w z (a ^ 2) := by
  rw [show normSq u = ∑ i : I, (fun x => u x i) ^ 2 by
        ext x
        simp [normSq, Finset.sum_apply]]
  exact Submodule.sum_mem _ fun i _ => space_pow w z ha (hu i) 2

lemma mono_space {B D : ℝ} (h : B ≤ D) :
    space w z D ≤ space w z B :=
  Submodule.span_mono (Set.image_mono fun _ hx => h.trans hx)

def parity (m : ℕ) : Fin 2 := ⟨m % 2, by omega⟩
def qrow (u : W → I → ℝ) (d : ℕ) (b : Fin 2) : W → ℝ :=
  fun x => (Real.sqrt (normSq u x)) ^ b.val / (Real.sqrt (normSq u x)) ^ d

def term (u : W → I → ℝ) (P : Polynomial ℝ) (d l : ℕ) (y : W) : W → ℝ :=
  (P.coeff l / (Real.sqrt (normSq u y)) ^ l) •
    ((dotCol u y) ^ l * normSq u ^ ((d - l) / 2))

lemma term_mem (hu : ∀ i, (fun x => u x i) ∈ space w z a)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (P : Polynomial ℝ)
    (d l : ℕ) (hl : l ≤ d) (y : W) :
    term u P d l y ∈ space w z (a ^ d) := by
  refine Submodule.smul_mem _ _ (mono_space w z ?_ (space_mul w z
    (pow_nonneg ha l) (pow_nonneg (sq_nonneg _) ((d-l)/2))
    (space_pow w z ha (dotCol_mem w z hu y) l)
    (space_pow w z (sq_nonneg a) (normSq_mem w z hu ha) ((d-l)/2))))
  rw [← pow_mul, ← pow_add]
  exact pow_le_pow_of_le_one ha ha' (by omega)

lemma term_ident {b t e f : ℝ} (he : 0 < e) (hf : 0 < f)
    {d l : ℕ} (hl : l ≤ d) :
    (Real.sqrt e ^ (parity (d-l)).val / Real.sqrt e ^ d) *
      (b / Real.sqrt f ^ l * (t ^ l * e ^ ((d-l)/2))) =
      b * (t / Real.sqrt (e*f)) ^ l := by
  have he' := Real.sqrt_pos.mpr he
  have hf' := Real.sqrt_pos.mpr hf
  rw [Real.sqrt_mul he.le, div_pow, mul_pow]
  rw [show e ^ ((d-l)/2) = Real.sqrt e ^ (2*((d-l)/2)) by
    rw [pow_mul, Real.sq_sqrt he.le]]
  have hpow : Real.sqrt e ^ d = Real.sqrt e ^ l *
      Real.sqrt e ^ (parity (d-l)).val * Real.sqrt e ^ (2*((d-l)/2)) := by
    rw [← pow_add, ← pow_add]; congr 1; unfold parity; dsimp; omega
  rw [hpow]
  field_simp

lemma two_scalings (hu : ∀ i, (fun x => u x i) ∈ space w z a)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hne : ∀ x, 0 < normSq u x)
    (P : Polynomial ℝ) (d : ℕ) (hd : P.natDegree ≤ d) (y : W) :
    ∃ g : Fin 2 → W → ℝ, (∀ b, g b ∈ space w z (a ^ d)) ∧
      evaluate u P y = ∑ b, qrow u d b * g b := by
  let g (b : Fin 2) := ∑ l ∈ Finset.range (d+1),
     if parity (d-l) = b then term u P d l y else 0
  refine ⟨g, ?_, ?_⟩
  · intro b
    refine Submodule.sum_mem _ (fun l hl => ?_)
    split
    · exact term_mem w z hu ha ha' P d l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) y
    · exact Submodule.zero_mem _
  · ext x
    rw [evaluate, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
    simp only [Finset.sum_apply, Pi.mul_apply, g, Pi.zero_apply, ite_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l hl
    have e := term_ident (b := P.coeff l) (t := dotCol u y x) (hne x) (hne y)
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
    simpa [term, qrow, mul_ite] using e.symm

/-- Weighted compression across a finite family of polynomials in the
same scalar coordinates. No identifications between vector spaces over
different codes enter the rank estimate. -/
theorem rank_polynomial [Fintype W] [Fintype J] (j d : J → ℕ)
    (Y P : J → Polynomial ℝ)
    (hY : ∀ i, (Y i).natDegree ≤ j i) (hP : ∀ i, (P i).natDegree ≤ d i)
    (u : J → W → I → ℝ)
    (hu : ∀ i x k, u i x k = (Y i).eval (z x k))
    (hne : ∀ i x, 0 < normSq (u i) x) (K : Matrix W W ℝ)
    (hK : ∀ x y, K x y = ∏ i, evaluate (u i) (P i) y x) :
    K.rank * (∏ i, w.r (j i) ^ d i) ≤ 2 ^ Fintype.card J * w.Z ^ Fintype.card I := by
  have hr := compressed_rank w z (fun i => w.r (j i) ^ d i)
    (fun i => pow_pos (w.pos _) _) (fun i => qrow (u i) (d i)) K
    (fun i => evaluate (u i) (P i)) hK
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hr
  refine hr (fun i y => two_scalings w z ?_ (w.pos (j i)).le
    ((w.mono (Nat.zero_le _)).trans (le_of_eq w.zero)) (hne i) (P i) (d i) (hP i) y)
  intro k
  simp_rw [hu]
  exact poly_mem w z k (Y i) (hY i)

end BrightABC.Compress
