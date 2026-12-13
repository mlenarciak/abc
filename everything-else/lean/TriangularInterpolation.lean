import FractionalInterpolation

/-!
A tilted triangular interpolation grid. We measure the weighted total
degree in y and j/M of a test point in addition to the cap on j.
This permits vertical finite differences of order d on a fiber while
keeping |y| + q d small.
-/

namespace FractionalInterpolation

variable {ι A : Type*} [AddCommGroup A]

omit [AddCommGroup A] in
def mirror (f : Table ι A) : Table ι A := fun j y => f (-j) y

lemma Killed.reflect {g d : ℕ → ℕ} {v : ℕ → Multiset ι} {r : ℕ}
    {f : Table ι A} {L M : ℕ}
    (h : Killed d v r L f) (hp : ∃ i ≤ r, d i = M ∧ v i = 0)
    (hc : ∀ i ≤ r, ∃ k : ℕ, d i + g i = M*k) : Killed g v r L (mirror f) := by
  induction L generalizing f with
  | zero =>
    rw [Killed] at h ⊢
    rw [h]
    rfl
  | succ L ih =>
    rw [Killed] at h ⊢
    intro i hi
    obtain ⟨k,hk⟩ := hc i hi
    obtain ⟨j,hj,e1,e2⟩ := hp
    rw [show delta (g i) (v i) (mirror f) =
        mirror (delta (-(g i:ℤ)) (v i) f) by
          funext u y
          simp [delta_apply,mirror,add_comm]]
    apply ih
    apply Killed.change k (M:=M)
    · have he : -(g i:ℤ)+(M:ℤ)*k = d i := by
        have h0 := congrArg (fun z : ℕ => (z:ℤ)) hk
        simp only [Nat.cast_add,Nat.cast_mul] at h0
        omega
      rw [he]
      exact h i hi
    · simpa [e1,e2] using h j hj

lemma triangular_count {s b a d G M : ℕ} (hs : 0 < s) (hM : 0 < M) (hG : G ≤ M)
    (ha : s*a ≤ b*M) (h : (s*M)*(d-a) ≤ (b*M-s*a)*G) (n : ℕ) :
    ∃ k w : ℕ, w ≤ a*n+M ∧ w+G*k = d*n ∧ (s*M)*k+s*w ≤ b*M*n+s*M := by
  have ha' : b*M-s*a+s*a=b*M := by omega
  by_cases h0 : G = 0
  · rw [h0,mul_zero] at h
    have hh := Nat.eq_zero_of_le_zero h
    have h1 := (mul_eq_zero.mp hh).resolve_left (Nat.mul_pos hs hM).ne'
    have h2 : d ≤ a := by omega
    refine ⟨0,d*n,by have := Nat.mul_le_mul_right n h2; omega,by simp,?_⟩
    rw [mul_zero,zero_add,← mul_assoc]
    exact (Nat.mul_le_mul_right n ((Nat.mul_le_mul_left s h2).trans ha)).trans
      (Nat.le_add_right _ _)
  let c := (d-a)*n
  have hp : 0 < G := Nat.pos_of_ne_zero h0
  have hdiv := Nat.mod_lt c hp
  have hr := Nat.div_add_mod c G
  have hx : s*M*(c/G) ≤ (b*M-s*a)*n := by
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
      _ = s*M*((c/G)*G) := by rw [mul_assoc]
      _ ≤ s*M*c := Nat.mul_le_mul_left _ (Nat.div_mul_le_self c G)
      _ = (s*M)*(d-a)*n := by rw [mul_assoc (s*M)]
      _ ≤ (b*M-s*a)*G*n := Nat.mul_le_mul_right _ h
      _ = _ := by ring
  have hc : c = d*n-a*n := by rw [← Nat.sub_mul]
  let w := d*n-G*(c/G)
  have hw : w ≤ a*n+M := by unfold w; omega
  refine ⟨c/G,w,hw,by unfold w; omega,?_⟩
  calc
    _ ≤ (b*M-s*a)*n+s*(a*n+M) := Nat.add_le_add hx (Nat.mul_le_mul_left s hw)
    _ = (b*M-s*a+s*a)*n+s*M := by ring
    _ = _ := by rw [ha']

/-- s and b are the denominator and numerator of the cost 1+δ. -/
def TriTest (f : Table ι A) (a b s M N L : ℕ) : Prop :=
  ∀ (j : ℕ) (y : Multiset ι), j < a*L+M*N+M →
    s*M*y.card+s*j ≤ b*M*L+s*M*(N+1) → f (-j) y = 0

lemma TriTest.compress {f : Table ι A} {a b s M N L G t m : ℕ}
    (ht : TriTest f a b s M (N+1) L) (hs : 0 < s) (hM : 0 < M) (hsb : s ≤ b)
    (ha : s*a ≤ b*M) (hm : m ≤ L) (hG : G ≤ M) (h : s*M*(t-a) ≤ (b*M-s*a)*G)
    {w z : Multiset ι} (hw : w.card ≤ 1) (hz : z.card ≤ 1) (hp : delta G w f = 0) :
    TriTest (shift (-(t:ℤ)*m) 0 ((delta t z)^[m] f)) a b s M N (L-m) := by
  intro j y hj hy
  simp only [shift, add_zero]
  apply zero_diff
  intro n hn
  obtain ⟨k,d,hd,he,hk⟩ := triangular_count hs hM hG ha h (m-n)
  rw [← shift_many hp _ _ k]
  have hidx : -(j:ℤ)+ -(t:ℤ)*m+t*n+G*k = -((j+d : ℕ) : ℤ) := by
    have hu := congrArg (fun z : ℕ => (z:ℤ)) he
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hn] at hu
    rw [Nat.cast_add]
    rw [show (G:ℤ)*k = (t:ℤ)*(m-n)-d by omega]
    ring
  rw [hidx]
  apply ht
  · have h1 := Nat.mul_le_mul_left a hm
    rw [Nat.mul_sub] at hj hd
    rw [mul_add,mul_one]
    omega
  · rw [Multiset.card_add,Multiset.card_add,Multiset.card_nsmul,Multiset.card_nsmul]
    have h1 : s*M*(n*z.card) ≤ b*M*n := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_right M hsb)
        (by simpa using Nat.mul_le_mul_left n hz)
    have h2 : s*M*(k*w.card) ≤ s*M*k := by
      exact Nat.mul_le_mul_left _ (by simpa using Nat.mul_le_mul_left k hw)
    have h3 := Nat.mul_le_mul_left (b*M) hn
    have h4 := Nat.mul_le_mul_left (b*M) hm
    rw [Nat.mul_sub] at hy hk
    rw [mul_add,mul_add,mul_add s j d,mul_add (s*M) (N+1) 1,mul_one]
    omega

variable {g : ℕ → ℕ} {v : ℕ → Multiset ι} {r : ℕ}

/-- The order of the labels can be arbitrary. The predecessor of i
can be any earlier label k with a sufficiently long u shift. -/
structure Triangle (g : ℕ → ℕ) (v : ℕ → Multiset ι) (r a b s M : ℕ) : Prop where
  spos : 0 < s
  sb : s ≤ b
  bound : s*a ≤ b*M
  Mpos : 0 < M
  size : ∀ i ≤ r, g i ≤ M ∧ (v i).card ≤ 1
  prev : ∀ i ≤ r, g i ≤ a ∨ ∃ k < i, s*M*(g i-a) ≤ (b*M-s*a)*g k
  period : ∃ i ≤ r, g i = M ∧ v i = 0
  covers : ∀ j : ι, ∃ i ≤ r, v i = {j}

/-- Descend through the directions and then through their multiplicities.
Earlier directions act as the identity before each compression. -/
lemma Triangle.step {a b s M : ℕ} (H : Triangle g v r a b s M)
    (N i L : ℕ) (e : i+N = r+1) {f : Table ι A}
    (ho : Killed g v r L f) (ht : TriTest f a b s M N L)
    (hprev : ∀ k < i, delta (g k) (v k) f = 0) : f = 0 := by
  induction N generalizing i L f with
  | zero =>
    obtain ⟨j,hj,h1,h2⟩ := H.period
    have hper : delta M 0 f = 0 := by simpa [h1,h2] using hprev j (by omega)
    apply terminal (a:=0) (b:=0) (s:=1) (L:=0) H.Mpos hper
    · intro l
      obtain ⟨u,hu,hv⟩ := H.covers l
      exact ⟨g u, by simpa [hv] using hprev u (by omega)⟩
    · intro k y hk hy
      simp only [add_zero,zero_add,mul_zero,one_mul] at hk hy
      by_cases hk0 : k = 0
      · subst k
        have hh := ht 0 y (by omega) (by rw [show y.card = 0 by omega]; simp)
        simpa using hh
      have hh := ht (M-k) y (by omega) (by
        rw [show y.card = 0 by omega,mul_zero,zero_add,zero_add,mul_one]
        exact (Nat.mul_le_mul_left s (Nat.sub_le M k)).trans (Nat.le_add_left _ _))
      have hshift := shift_many hper (-((M-k:ℕ):ℤ)) y 1
      rw [one_smul,add_zero,Nat.cast_one,mul_one,
          show -((M-k:ℕ):ℤ)+M = k by omega,hh] at hshift
      exact hshift
  | succ N ih =>
    have hi : i ≤ r := by omega
    obtain ⟨G,w,hG,hw,hstep,hp⟩ : ∃ G : ℕ, ∃ w : Multiset ι,
        G ≤ M ∧ w.card ≤ 1 ∧ s*M*(g i-a) ≤ (b*M-s*a)*G ∧ delta G w f = 0 := by
      rcases H.prev i hi with h|⟨k,hk,h⟩
      · exact ⟨0,0,by omega,by simp,by simp [Nat.sub_eq_zero_of_le h],by
          funext j y
          simp [delta_apply]⟩
      · exact ⟨g k,v k,(H.size k (by omega)).1,(H.size k (by omega)).2,h,hprev k hk⟩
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
          (ht.compress H.spos H.Mpos H.sb H.bound hm.le hG hstep hw (H.size i hi).2 hp)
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

/-- The dual monomial span theorem. One may take b/s = 1+δ and
g(i+1) = a + floor((1+δ-a/M) g(i)) until the period M is reached. -/
theorem Triangle.interpolation {a b s M L : ℕ} (H : Triangle g v r a b s M)
    {f : Table ι A} (ho : Killed g v r L f)
    (ht : TriTest f a b s M (r+1) L) : f = 0 :=
  H.step (r+1) 0 L (by omega) ho ht (by omega)

variable {K : Type*} [Field K] {d : ℕ → ℕ} {M q : ℕ} {W : ℕ → Table ι K → Prop}
/-- A function of weighted degree less than n is determined by the
finite tilted simplex. Horizontal coordinates x may be negative. -/
theorem triangle_vanishing [Fact (Nat.Prime q)] [CharP K q] {V : ι → ℤ}
    {a b s n : ℕ} (H : Triangle g v r a b s M) (HW : Filtration q W)
    (hp : ∃ i ≤ r, d i = M ∧ v i = 0)
    (hc : ∀ i ≤ r, ∃ k : ℕ, d i + g i = M*k)
    (hV : ∀ i ≤ r, d i = M ∧ v i = 0 ∨
      ∃ t : ℤ, (d i:ℤ) = M*q*t+dot V (v i))
    {f : Table ι K} (hf : W n f)
    (ht : ∀ (x : ℤ) (y : Multiset ι),
      0 ≤ M*q*x+dot V y →
      M*q*x+dot V y < ((a*(n+q-1)+M*(r+1)+M : ℕ) : ℤ) →
      s*M*y.card+s*(M*q*x+dot V y).toNat ≤ b*M*(n+q-1)+s*M*(r+1+1) → f x y = 0) :
    f = 0 := by
  have hq : 0 < q := (Fact.out : Nat.Prime q).pos
  have hM := H.Mpos
  have hB : (M:ℤ)*q ≠ 0 := mul_ne_zero (by omega) (by omega)
  apply expand_zero hB V
  have hx : Killed d v r (n+q-1) (expand ((M:ℤ)*q) V f) :=
    (HW.lift hB hV).consume (n+q-1) n 0 hq (by omega) ⟨f,hf,rfl⟩
  have hm : mirror (expand ((M:ℤ)*q) V f) = 0 := by
    apply H.interpolation (hx.reflect hp hc)
    intro j y hj hy
    simp only [mirror,neg_neg,expand]
    split
    next h =>
      have he := Int.emod_add_mul_ediv ((j:ℤ)-dot V y) ((M:ℤ)*q)
      rw [h,zero_add] at he
      apply ht _ _ _ _ _ <;> rw [he] <;> try omega
      simpa using hy
    next => rfl
  funext j y
  simpa [mirror] using congrFun (congrFun hm (-j)) y

/-- The finite rational interpolation theorem for integer-valued
polynomials. Divide all values by q repeatedly to avoid choosing a
primitive representative. The result is equality of functions. -/
theorem integer_triangle_vanishing {R0 : Type*} [Field R0] [CharZero R0]
    [Fact (Nat.Prime q)] {V : ι → ℤ}
    {a b s n : ℕ} (H : Triangle g v r a b s M)
    (hp : ∃ i ≤ r, d i = M ∧ v i = 0)
    (hc : ∀ i ≤ r, ∃ k : ℕ, d i + g i = M*k)
    (hV : ∀ i ≤ r, d i = M ∧ v i = 0 ∨
      ∃ t : ℤ, (d i:ℤ) = M*q*t+dot V (v i))
    {F : Table ι ℤ} (hf : Poly q n (reduce R0 F))
    (ht : ∀ (x : ℤ) (y : Multiset ι),
      0 ≤ M*q*x+dot V y →
      M*q*x+dot V y < ((a*(n+q-1)+M*(r+1)+M : ℕ) : ℤ) →
      s*M*y.card+s*(M*q*x+dot V y).toNat ≤ b*M*(n+q-1)+s*M*(r+1+1) → F x y = 0) :
    F = 0 := by
  have hprime := Fact.out (p:=Nat.Prime q)
  have hlo : (q:R0) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
  have hdiv : ∀ k : ℕ, ∀ x y, (q:ℤ)^k ∣ F x y := by
    intro k
    induction k generalizing F with
    | zero => simp
    | succ k ih =>
      have hz : reduce (ZMod q) F = 0 := by
        apply triangle_vanishing (K:=ZMod q) (q:=q) (n:=n) H (polynomial_filtration R0 q) hp hc hV ⟨F,hf,rfl⟩
        intro x y h1 h2 h3
        simp [reduce,ht _ _ h1 h2 h3]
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
        intro x y h1 h2 h3
        simp [F',ht _ _ h1 h2 h3])
      intro x y
      rw [pow_succ,← he x y]
      exact mul_dvd_mul_right (hi x y) _
  funext x y
  change F x y = 0
  by_contra hn
  have h := Int.natAbs_dvd_natAbs.mpr (hdiv (F x y).natAbs x y)
  rw [Int.natAbs_pow,Int.natAbs_natCast] at h
  exact (not_le_of_gt (Nat.lt_pow_self hprime.one_lt)) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) h)

end FractionalInterpolation
