module

/- A fixed finite menu of integral blocks suffices, even if the successful
   block varies with the characteristic. -/

public import RankBlocks
public import OAI.NumberTheory.ABC.Transport.Defs
import Mathlib.Data.Nat.Prime.Infinite
import OAI.NumberTheory.Transcendence.Shared.Rank

noncomputable section

namespace ABCHeight.Displacement

open Matrix Real Finset OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC.Transport

private theorem eventually_rank {I : Type} [Fintype I] (R : Matrix I I ℤ) :
    ∃ M : ℕ, ∀ (p : ℕ) [Fact p.Prime], M ≤ p →
      (R.map (Int.castRingHom ℝ)).rank ≤ (red p R).rank := by
  let A := R.map (Int.castRingHom ℝ)
  obtain ⟨f,g,fg⟩ := (A.le_rank_iff_minor _).mp le_rfl
  let n : ℤ := (R.submatrix f g).det
  have hn : n ≠ 0 := by
    intro h
    apply fg
    have := congrArg (Int.castRingHom ℝ) h
    rw [map_zero] at this
    unfold n at this
    rw [RingHom.map_det] at this
    exact this
  refine ⟨n.natAbs+1, ?_⟩
  intro p hp h
  apply ((red p R).le_rank_iff_minor _).mpr
  refine ⟨f,g,?_⟩
  intro hd
  have hz : (n : ZMod p) = 0 := by
    change Int.castRingHom (ZMod p) (R.submatrix f g).det = 0
    rw [RingHom.map_det]
    exact hd
  have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp hz
  have dv' : p ∣ n.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr dv
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) dv'
  omega

/-- An integral block family indexed by a fixed finite set. Arbitrarily
large prime witnesses suffice to transfer at least one rank bound. -/
public theorem fixed_block {J : Type} [Fintype J] {I : J → Type}
    [∀ j, Fintype (I j)] (R : ∀ j, Matrix (I j) (I j) ℤ) (r : J → ℝ)
    (test : ∀ M : ℕ, ∃ p : ℕ, ∃ _ : Fact p.Prime, M ≤ p ∧
      ∃ j, LowRank (r j) (red p (R j))) :
    ∃ j, LowRank (r j) ((R j).map (Int.castRingHom ℝ)) := by
  choose M hM using fun j => eventually_rank (R j)
  obtain ⟨p,hp,le,j,hj⟩ := test (univ.sup M)
  have he : M j ≤ p := (le_sup (mem_univ j)).trans le
  exact ⟨j, (Nat.cast_le.mpr (hM j p he)).trans hj⟩

#print axioms fixed_block
/-- A rank lower bound from triangular blocks of arbitrary sizes. The row
and column selections need not be provided with injectivity proofs. -/
public theorem triangular_rank {K ι τ J : Type} [Field K] [Fintype τ]
    [Fintype J] [LinearOrder J] {I : J → Type} [∀ j, Fintype (I j)]
    (A : Matrix ι τ K) (f : ∀ j, I j → ι) (g : ∀ j, I j → τ)
    (ht : ∀ i j, j < i → ∀ r c, A (f i r) (g j c) = 0) :
    ∑ i, (A.submatrix (f i) (g i)).rank ≤ A.rank := by
  classical
  let D (i : J) := A.submatrix (f i) (g i)
  choose u v huv using fun i => ((D i).le_rank_iff_minor _).mp le_rfl
  let T := Σ i : J, Fin (D i).rank
  let F : T → ι := fun i => f i.1 (u i.1 i.2)
  let G : T → τ := fun i => g i.1 (v i.1 i.2)
  let C := A.submatrix F G
  let b : T → J := fun i => i.1
  have hc : C.BlockTriangular b := by
    intro i j h
    exact ht _ _ h _ _
  have hn : C.det ≠ 0 := by
    rw [hc.det_fintype]
    apply prod_ne_zero_iff.mpr
    intro i _
    let e : Fin (D i).rank ≃ {t : T // b t = i} :=
      Equiv.ofBijective (fun r => ⟨⟨i,r⟩,rfl⟩) (by
        constructor
        · intro x y he
          change (⟨⟨i,x⟩,rfl⟩ : {t : T // b t = i}) = ⟨⟨i,y⟩,rfl⟩ at he
          cases he
          rfl
        · rintro ⟨⟨i',r⟩,hi⟩
          change i' = i at hi
          subst i'
          exact ⟨r,rfl⟩)
    rw [← det_submatrix_equiv_self e]
    exact huv i
  have h := le_rank_of_submatrix_det_ne_zero (M := A) (f := F) (g := G) hn
  simpa only [T,D,Fintype.card_sigma,Fintype.card_fin] using h

/-- At least one diagonal block has relative rank at most the overall
column-normalized rank if the diagonal blocks account for all columns. -/
public theorem triangular_choice {K ι τ J : Type} [Field K] [Fintype τ]
    [Fintype J] [LinearOrder J] [Nonempty J] {I : J → Type} [∀ j, Fintype (I j)]
    {A : Matrix ι τ K} (f : ∀ j, I j → ι) (g : ∀ j, I j → τ)
    (ht : ∀ i j, j < i → ∀ r c, A (f i r) (g j c) = 0)
    (hc : ∑ i, Fintype.card (I i) = Fintype.card τ)
    {δ : ℝ} (low : LowRank (δ*Fintype.card τ) A) :
    ∃ i, LowRank (δ*Fintype.card (I i)) (A.submatrix (f i) (g i)) := by
  by_contra! h
  have hz : ∑ i, δ*(Fintype.card (I i):ℝ) <
      ∑ i, ((A.submatrix (f i) (g i)).rank:ℝ) :=
    sum_lt_sum_of_nonempty univ_nonempty (fun i _ => lt_of_not_ge (h i))
  rw [← mul_sum, ← Nat.cast_sum, hc, ← Nat.cast_sum] at hz
  exact hz.not_ge ((Nat.cast_le.mpr (triangular_rank A f g ht)).trans low)

#print axioms triangular_choice
/-- A triangular display of a prime-dependent matrix by a finite family
of integral diagonal blocks. The display and multiplicities may vary. -/
public structure Display {J : Type} {I : J → Type} [∀ j, Fintype (I j)]
    (R : ∀ j, Matrix (I j) (I j) ℤ) {ι τ : Type} [Fintype τ] {p : ℕ}
    (A : Matrix ι τ (ZMod p)) where
  S : Type
  [fin : Fintype S]
  [lin : LinearOrder S]
  [nemp : Nonempty S]
  idx : S → J
  rows : ∀ i, I (idx i) → ι
  cols : ∀ i, I (idx i) → τ
  tri : ∀ i j, j < i → ∀ r c, A (rows i r) (cols j c) = 0
  diag : ∀ i, A.submatrix (rows i) (cols i) = red p (R (idx i))
  count : ∑ i, Fintype.card (I (idx i)) = Fintype.card τ

attribute [instance] Display.fin Display.lin Display.nemp

open OAI.NumberTheory.ABC.Decoder Filter

/-- An actual Good leg and a triangular display imply a single fixed
real rank inequality. No choice of a filtration is implicit here. -/
public theorem transport_choice {J : Type} [Fintype J] {I : J → Type}
    [∀ j, Fintype (I j)] {G : Type} [Monoid G] {P : PacketSys G}
    {D : Type} [Fintype D] {x y : D → G} {R : Matrix D D ℤ} {h δ : ℝ}
    (good : Good P x y R h δ)
    (blocks : ∀ j, Matrix (I j) (I j) ℤ)
    (disp : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
        Nonempty (Display blocks (discrepancy ((P p).F ∘ x) ((P p).F ∘ y) (red p R)))) :
    ∃ j, LowRank (δ*Fintype.card (I j)) ((blocks j).map (Int.castRingHom ℝ)) := by
  apply fixed_block
  intro M
  obtain ⟨N,hN⟩ := eventually_atTop.1 (good.leaks.and disp)
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (max M N)
  have : Fact p.Prime := ⟨hpr⟩
  have hn := hN p (le_trans (le_max_right _ _) hp)
  obtain ⟨b⟩ := hn.2
  have le : Leaks (P p) x y R δ := by
    simpa only [one_mul] using hn.1 1
  unfold Leaks at le
  rw [mul_assoc, ← Nat.cast_mul, ← Fintype.card_prod] at le
  obtain ⟨i,hi⟩ := triangular_choice (I := fun i => I (b.idx i))
    b.rows b.cols b.tri b.count le
  rw [b.diag] at hi
  exact ⟨p,‹Fact p.Prime›,le_trans (le_max_left _ _) hp,b.idx i,hi⟩

#print axioms transport_choice
/-- The remaining hypotheses are the triangular display and, for each
block, the normalization, inverse, and two row bounds. -/
public theorem transport_bound {J : Type} [Fintype J] {I : J → Type}
    [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] [∀ j, Nonempty (I j)]
    {G : Type} [Monoid G] {P : PacketSys G}
    {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {x y : D → G} {R : Matrix D D ℤ} {h δ m z : ℝ}
    (good : Good P x y R h δ)
    (blocks : ∀ j, Matrix (I j × D) (I j × D) ℤ)
    (disp : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
        Nonempty (Display (I := fun j => I j × D) blocks
          (discrepancy ((P p).F ∘ x) ((P p).F ∘ y) (red p R))))
    (norm : ∀ j, ∃ (M L W : D → Matrix (I j) (I j) ℝ)
        (X Y : Matrix (I j × D) (I j × D) ℝ) (u v : ℝ),
      lift (I j) R * blockDiagonal M - blockDiagonal L * lift (I j) R =
        X * ((blocks j).map (Int.castRingHom ℝ)) * Y ∧
      (∀ i, W i * L i = 1) ∧ (∀ i, Bounded (W i) u) ∧
      (∀ i, Bounded (M i) v) ∧ u+v ≤ m*(3-3*z/4))
    (hm : 0 < m) (hh : 0 ≤ h) (he : 0 < δ) (he' : δ ≤ 1/4) :
    z ≤ 4 + 32*δ*(h+2)/(3*m) := by
  obtain ⟨j,hj⟩ := transport_choice (I := fun j => I j × D) good blocks disp
  obtain ⟨M,L,W,X,Y,u,v,eq,hi,hu,hv,gap⟩ := norm j
  refine taylor_bound good.det_ne good.row hi hu hv ?_ hm gap hh he he'
  rw [eq, mul_assoc, ← Nat.cast_mul, mul_comm (Fintype.card D), ← Fintype.card_prod]
  exact (hj.mul_left X).mul_right Y

#print axioms transport_bound




end ABCHeight.Displacement
