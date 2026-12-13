import TriangularInterpolation

/-!
For period L greater than the denominator M of the triangular cost,
choose consecutive directions M, M+1, ..., L. Each direction past
the first uses a single earlier shift per factor. The resulting cost
per step is M+1. This file builds on Notes 22 and 23.
-/

namespace FractionalInterpolation

variable {ι A : Type*} [AddCommGroup A]

def StepTest (f : Table ι A) (M B P L : ℕ) : Prop :=
  ∀ (j : ℕ) (y : Multiset ι), M*y.card+j ≤ B*L+P → f (-j) y = 0

lemma StepTest.compress {f : Table ι A} {M B P L t m : ℕ}
    (ht : StepTest f M B P L) (hb : M ≤ B) (hm : m ≤ L)
    {z : Multiset ι} (hz : z.card ≤ 1)
    (hprev : t ≤ B ∨ ∃ (G : ℕ) (w : Multiset ι), G ≤ t ∧
      M+(t-G) ≤ B ∧ w.card ≤ 1 ∧ delta G w f = 0) :
    StepTest (shift (-(t:ℤ)*m) 0 ((delta t z)^[m] f)) M B P (L-m) := by
  intro j y hy
  simp only [shift, add_zero]
  apply zero_diff
  intro n hn
  have hn1 : M*(n*z.card) ≤ M*n :=
    Nat.mul_le_mul_left _ (by simpa using Nat.mul_le_mul_left n hz)
  have hBL := Nat.mul_le_mul_left B hm
  rw [Nat.mul_sub] at hy
  rcases hprev with h | ⟨G,w,hg,hc,hw,hp⟩
  · have he : -(j:ℤ) + -(t:ℤ)*m+t*n = -((j+t*(m-n) : ℕ) : ℤ) := by
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hn]
      ring
    rw [he]
    apply ht
    rw [Multiset.card_add, Multiset.card_nsmul, mul_add]
    have hn2 := Nat.mul_le_mul_right n hb
    have hn3 := Nat.mul_le_mul_right (m-n) h
    rw [Nat.mul_sub B] at hn3
    have hbm := Nat.mul_le_mul_left B hn
    omega
  · rw [← shift_many hp _ _ (m-n)]
    have he : -(j:ℤ)+ -(t:ℤ)*m+t*n+G*((m-n:ℕ):ℤ) =
        -((j+(t-G)*(m-n) : ℕ) : ℤ) := by
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hn,Nat.cast_sub hg]
      ring
    rw [he]
    apply ht
    rw [Multiset.card_add,Multiset.card_add,Multiset.card_nsmul,Multiset.card_nsmul,
        mul_add,mul_add]
    have hn2 := Nat.mul_le_mul_right n hb
    have ht1 : M*((m-n)*w.card) ≤ M*(m-n) :=
      Nat.mul_le_mul_left _ (by simpa using Nat.mul_le_mul_left (m-n) hw)
    have ht2 := Nat.mul_le_mul_right (m-n) hc
    rw [add_mul,Nat.mul_sub B] at ht2
    have hbm := Nat.mul_le_mul_left B hn
    omega

variable {g : ℕ → ℕ} {v : ℕ → Multiset ι} {r : ℕ}

structure Stepped (g : ℕ → ℕ) (v : ℕ → Multiset ι) (r M B P : ℕ) : Prop where
  bound : M ≤ B
  Ppos : 0 < P
  size : ∀ i ≤ r, (v i).card ≤ 1
  prev : ∀ i ≤ r, g i ≤ B ∨ ∃ k < i, g k ≤ g i ∧ M+(g i-g k) ≤ B
  period : ∃ i ≤ r, g i = P ∧ v i = 0
  covers : ∀ j : ι, ∃ i ≤ r, v i = {j}


lemma Stepped.step {M B P : ℕ} (H : Stepped g v r M B P)
    (N i L : ℕ) (e : i+N = r+1) {f : Table ι A}
    (ho : Killed g v r L f) (ht : StepTest f M B P L)
    (hprev : ∀ k < i, delta (g k) (v k) f = 0) : f = 0 := by
  induction N generalizing i L f with
  | zero =>
    obtain ⟨j,hj,h1,h2⟩ := H.period
    have hper : delta P 0 f = 0 := by simpa [h1,h2] using hprev j (by omega)
    apply terminal (a:=0) (b:=0) (s:=1) (L:=0) H.Ppos hper
    · intro l
      obtain ⟨u,hu,hv⟩ := H.covers l
      exact ⟨g u, by simpa [hv] using hprev u (by omega)⟩
    · intro k y hk hy
      simp only [add_zero,zero_add,mul_zero,one_mul] at hk hy
      have hh := ht (P-k) y (by
        rw [show y.card = 0 by omega,mul_zero,zero_add]
        omega)
      have hshift := shift_many hper (-((P-k:ℕ):ℤ)) y 1
      rw [one_smul,add_zero,Nat.cast_one,mul_one,
          show -((P-k:ℕ):ℤ)+P = k by omega,hh] at hshift
      exact hshift
  | succ N ih =>
    have hi : i ≤ r := by omega
    let d := delta (g i) (v i) (A := A)
    have hm : ∀ m ≤ L, d^[m] f = 0 := by
      intro m hml
      induction hml using Nat.decreasingInduction with
      | self =>
        have t := ho.iter hi (le_refl L)
        rw [Nat.sub_self,Killed] at t
        exact t
      | of_succ m hm hnext =>
        let a' : ℤ := -(g i:ℤ)*m
        apply shift_cancel a'
        apply ih (i+1) (L-m) (by omega) ((ho.iter hi hm.le).translated a' 0)
          (ht.compress H.bound hm.le (H.size i hi) (by
            rcases H.prev i hi with h|⟨k,hk,h,h'⟩
            · exact Or.inl h
            · exact Or.inr ⟨g k,v k,h,h',H.size k (by omega),hprev k hk⟩))
        intro k hk
        rw [shift_comm]
        have h0 : delta (g k) (v k) (d^[m] f) = 0 := by
          by_cases hki : k = i
          · subst k
            rw [Function.iterate_succ_apply'] at hnext
            exact hnext
          · rw [(delta_comm (g k) (g i) (v k) (v i)).iterate_right m,hprev k (by omega)]
            exact Function.iterate_fixed (delta_zero _ _) _
        rw [h0]
        rfl
    exact hm 0 (Nat.zero_le _)


theorem Stepped.interpolation {M B P L : ℕ} (H : Stepped g v r M B P)
    {f : Table ι A} (ho : Killed g v r L f)
    (ht : StepTest f M B P L) : f = 0 :=
  H.step (r+1) 0 L (by omega) ho ht (by omega)

variable {K : Type*} [Field K] {d : ℕ → ℕ} {P q : ℕ} {W : ℕ → Table ι K → Prop}
/-- A function of weighted degree less than n is determined by the
finite tilted simplex. Horizontal coordinates x may be negative. -/
theorem stepped_vanishing [Fact (Nat.Prime q)] [CharP K q] {V : ι → ℤ}
    {M B n : ℕ} (H : Stepped g v r M B P) (HW : Filtration q W)
    (hp : ∃ i ≤ r, d i = P ∧ v i = 0)
    (hc : ∀ i ≤ r, ∃ k : ℕ, d i + g i = P*k)
    (hV : ∀ i ≤ r, d i = P ∧ v i = 0 ∨
      ∃ t : ℤ, (d i:ℤ) = P*q*t+dot V (v i))
    {f : Table ι K} (hf : W n f)
    (ht : ∀ (x : ℤ) (y : Multiset ι),
      0 ≤ P*q*x+dot V y →
      M*y.card+(P*q*x+dot V y).toNat ≤ B*(n+q-1)+P → f x y = 0) :
    f = 0 := by
  have hq : 0 < q := (Fact.out : Nat.Prime q).pos
  have hM := H.Ppos
  have hB : (P:ℤ)*q ≠ 0 := mul_ne_zero (by omega) (by omega)
  apply expand_zero hB V
  have hx : Killed d v r (n+q-1) (expand ((P:ℤ)*q) V f) :=
    (HW.lift hB hV).consume (n+q-1) n 0 hq (by omega) ⟨f,hf,rfl⟩
  have hm : mirror (expand ((P:ℤ)*q) V f) = 0 := by
    apply H.interpolation (hx.reflect hp hc)
    intro j y hy
    simp only [mirror,neg_neg,expand]
    split
    next h =>
      have he := Int.emod_add_mul_ediv ((j:ℤ)-dot V y) ((P:ℤ)*q)
      rw [h,zero_add] at he
      apply ht _ _ _ _ <;> rw [he] <;> try omega
    next => rfl
  funext j y
  simpa [mirror] using congrFun (congrFun hm (-j)) y

/-- The finite rational interpolation theorem for integer-valued
polynomials. Divide all values by q repeatedly to avoid choosing a
primitive representative. The result is equality of functions. -/
theorem integer_stepped_vanishing {R0 : Type*} [Field R0] [CharZero R0]
    [Fact (Nat.Prime q)] {V : ι → ℤ}
    {M B n : ℕ} (H : Stepped g v r M B P)
    (hp : ∃ i ≤ r, d i = P ∧ v i = 0)
    (hc : ∀ i ≤ r, ∃ k : ℕ, d i + g i = P*k)
    (hV : ∀ i ≤ r, d i = P ∧ v i = 0 ∨
      ∃ t : ℤ, (d i:ℤ) = P*q*t+dot V (v i))
    {F : Table ι ℤ} (hf : Poly q n (reduce R0 F))
    (ht : ∀ (x : ℤ) (y : Multiset ι),
      0 ≤ P*q*x+dot V y →
      M*y.card+(P*q*x+dot V y).toNat ≤ B*(n+q-1)+P → F x y = 0) :
    F = 0 := by
  have hprime := Fact.out (p:=Nat.Prime q)
  have hlo : (q:R0) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
  have hdiv : ∀ k : ℕ, ∀ x y, (q:ℤ)^k ∣ F x y := by
    intro k
    induction k generalizing F with
    | zero => simp
    | succ k ih =>
      have hz : reduce (ZMod q) F = 0 := by
        apply stepped_vanishing (K:=ZMod q) (q:=q) (n:=n) H (polynomial_filtration R0 q) hp hc hV ⟨F,hf,rfl⟩
        intro x y h1 h2
        simp [reduce,ht _ _ h1 h2]
      have hq : ∀ x y, (q:ℤ) ∣ F x y := by
        intro x y
        exact (CharP.intCast_eq_zero_iff (ZMod q) q _).mp (congrFun (congrFun hz x) y)
      let F' : Table ι ℤ := fun x y => F x y / q
      have he : ∀ x y, F' x y * q = F x y := fun x y => Int.ediv_mul_cancel (hq x y)
      have hd : Poly q n (reduce R0 F') := by
        have eq : reduce R0 F' = fun x y => (q:R0)⁻¹ * reduce R0 F x y := by
          funext x y
          simp only [reduce]
          rw [← he x y,Int.cast_mul,Int.cast_natCast,mul_comm _ (q:R0),
             inv_mul_cancel_left₀ hlo]
        rw [eq]
        exact .scale _ hf
      have hi := ih hd (by
        intro x y h1 h2
        simp [F',ht _ _ h1 h2])
      intro x y
      rw [pow_succ,← he x y]
      exact mul_dvd_mul_right (hi x y) _
  funext x y
  change F x y = 0
  by_contra hn
  have h := Int.natAbs_dvd_natAbs.mpr (hdiv (F x y).natAbs x y)
  rw [Int.natAbs_pow,Int.natAbs_natCast] at h
  exact (not_le_of_gt (Nat.lt_pow_self hprime.one_lt)) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) h)

def consecutiveV (r : ℕ) (i : ℕ) : Multiset (Fin r) :=
  if h : i < r then {⟨i,h⟩} else 0

theorem consecutive_stepped (r M : ℕ) (hM : 0 < M) :
    Stepped (fun i => M+i) (consecutiveV r) r M (M+1) (M+r) := by
  constructor
  · omega
  · omega
  · intro i _
    unfold consecutiveV
    split <;> simp
  · intro i _
    cases i with
    | zero => exact Or.inl (by omega)
    | succ i => exact Or.inr ⟨i, by omega, by omega, by omega⟩
  · exact ⟨r, le_rfl, rfl, by simp [consecutiveV]⟩
  · intro i
    exact ⟨i.val, i.isLt.le, by simp [consecutiveV, i.isLt]⟩

private lemma representative {P q g : ℕ} (hP : 0 < P) (hq : 0 < q)
    (v : ℤ) (hv : (P:ℤ) ∣ v+g) :
    ∃ d k : ℕ, d+g=P*k ∧ ∃ t : ℤ, (d:ℤ)=P*q*t+v := by
  let c := (P:ℤ)*q
  have hc : 0 < c := by unfold c; positivity
  let d := (v%c).toNat
  have hd : (d:ℤ) = c * (-(v/c)) + v := by
    have hu := Int.emod_add_mul_ediv v c
    rw [Int.toNat_of_nonneg (Int.emod_nonneg v hc.ne'),mul_neg]
    omega
  have hx : (P:ℤ) ∣ ((d+g:ℕ):ℤ) := by
    rw [Nat.cast_add,hd,add_assoc]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hv
  obtain ⟨k,hk⟩ := Int.natCast_dvd_natCast.mp hx
  exact ⟨d,k,hk,-(v/c),hd⟩
/-- Tilt whose effective ratio of x weight to polynomial weight is
$1+r/M$, but whose size inflation is only $1+1/M$ up to translations. -/
theorem integer_consecutive_vanishing {R0 : Type*} [Field R0] [CharZero R0]
    [Fact (Nat.Prime q)] {V : Fin r → ℤ}
    {M n : ℕ} (hM : 0 < M)
    (hV : ∀ i : Fin r, ((M+r:ℕ):ℤ) ∣ V i + ((M+i.val:ℕ):ℤ))
    {F : Table (Fin r) ℤ} (hf : Poly q n (reduce R0 F))
    (ht : ∀ (x : ℤ) (y : Multiset (Fin r)),
      0 ≤ ((M+r:ℕ):ℤ)*q*x+dot V y →
      M*y.card+(((M+r:ℕ):ℤ)*q*x+dot V y).toNat ≤ (M+1)*(n+q-1)+(M+r) →
      F x y = 0) : F = 0 := by
  have hp : 0 < M+r := by omega
  have hq : 0 < q := (Fact.out : Nat.Prime q).pos
  have hex (i : ℕ) (hi : i ≤ r) : ∃ d : ℕ, (∃ k : ℕ, d+(M+i)=(M+r)*k) ∧
      (i=r → d=M+r) ∧ (i<r → ∃ t : ℤ,
        (d:ℤ)=((M+r:ℕ):ℤ)*q*t+dot V (consecutiveV r i)) := by
    rcases hi.eq_or_lt with he|hl
    · subst i
      exact ⟨M+r,⟨2,by omega⟩,fun _ => rfl, by omega⟩
    obtain ⟨d,k,hk,h⟩ := representative hp hq _ (hV ⟨i,hl⟩)
    exact ⟨d,⟨k,hk⟩,by omega,fun _ => by simpa [dot,consecutiveV,hl] using h⟩
  choose! d hd using hex
  refine integer_stepped_vanishing (d:=d) (V:=V) (consecutive_stepped r M hM)
    ?_ (fun i hi => (hd i hi).1) ?_ hf ht
  · exact ⟨r,le_rfl,(hd r le_rfl).2.1 rfl,by simp [consecutiveV]⟩
  · intro i hi
    rcases hi.eq_or_lt with he|hl
    · subst i
      exact Or.inl ⟨(hd r le_rfl).2.1 rfl,by simp [consecutiveV]⟩
    exact Or.inr ((hd i hi).2.2 hl)

end FractionalInterpolation

#print axioms FractionalInterpolation.integer_consecutive_vanishing
