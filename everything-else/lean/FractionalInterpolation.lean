import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.CharP.LinearMaps
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Multiset.AddSub
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Ring.Periodic

/-!
Fractional interpolation on a tilted simplex, in the dual formulation.
A value f j y is the value of an additive functional on u^j Y^y.
Multiplication by u^g Y^v - 1 is the difference operator delta below.
We allow integral powers of u. On the quotient this is automatic since
(u^M - 1)^L = 0. No restriction on the characteristic is needed.
-/

namespace FractionalInterpolation

variable {ι A : Type*} [AddCommGroup A]

abbrev Table (ι A : Type*) := ℤ → Multiset ι → A

def shift (a : ℤ) (v : Multiset ι) (f : Table ι A) : Table ι A :=
  fun k y => f (k+a) (y+v)

def delta (a : ℤ) (v : Multiset ι) (f : Table ι A) : Table ι A :=
  shift a v f - f

lemma delta_apply (a : ℤ) (v : Multiset ι) (f : Table ι A) (k y) :
    delta a v f k y = f (k+a) (y+v) - f k y := rfl

lemma delta_zero (a : ℤ) (v : Multiset ι) :
    delta a v (0 : Table ι A) = 0 := by
  funext k y
  simp [delta_apply]

lemma shift_comm (a b : ℤ) (v w : Multiset ι) :
    Function.Commute (delta a v) (shift b w : Table ι A → Table ι A) := by
  intro f
  funext k y
  simp only [delta_apply, shift, add_right_comm]

lemma delta_comm (a b : ℤ) (v w : Multiset ι) :
    Function.Commute (delta a v) (delta b w : Table ι A → Table ι A) := by
  intro f
  funext k y
  simp only [delta_apply]
  rw [add_right_comm k a b, add_right_comm y v w]
  abel

lemma shift_cancel {f : Table ι A} (a : ℤ) (h : shift a 0 f = 0) : f = 0 := by
  funext k y
  simpa [shift] using congrFun (congrFun h (k-a)) y

lemma shift_many {f : Table ι A} {a : ℤ} {v : Multiset ι}
    (h : delta a v f = 0) (k : ℤ) (y : Multiset ι) (j : ℕ) :
    f (k+a*j) (y+j • v) = f k y := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hh := congrFun (congrFun h (k+a*j)) (y+j • v)
    simp only [delta_apply, Pi.zero_apply, sub_eq_zero] at hh
    rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, succ_nsmul, ← add_assoc, hh, ih]

lemma zero_diff {f : Table ι A} (a : ℤ) (v : Multiset ι) (m : ℕ)
    (k : ℤ) (y : Multiset ι)
    (h : ∀ j ≤ m, f (k+a*j) (y+j • v) = 0) :
    (delta a v)^[m] f k y = 0 := by
  induction m generalizing k y with
  | zero => simpa using h 0 le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', delta_apply]
    have h1 : (delta a v)^[m] f (k+a) (y+v) = 0 := by
      apply ih
      intro j hj
      have hh := h (j+1) (by omega)
      rw [Nat.cast_succ, mul_add, mul_one, succ_nsmul, ← add_assoc, ← add_assoc,
        add_right_comm k (a*j) a, add_right_comm y (j • v) v] at hh
      exact hh
    rw [h1, ih k y (fun j hj => h j (by omega)), sub_zero]

/-- Every mixed difference of order n in the listed directions vanishes. -/
def Killed (g : ℕ → ℕ) (v : ℕ → Multiset ι) (r : ℕ) : ℕ → Table ι A → Prop
 | 0, f => f = 0
 | n+1, f => ∀ i ≤ r, Killed g v r n (delta (g i) (v i) f)

variable {g : ℕ → ℕ} {v : ℕ → Multiset ι} {r : ℕ}

lemma Killed.translated {f : Table ι A} {L : ℕ} (h : Killed g v r L f)
    (a : ℤ) (w : Multiset ι) : Killed g v r L (shift a w f) := by
  induction L generalizing f with
  | zero =>
    simp only [Killed] at h ⊢
    rw [h]
    rfl
  | succ L ih =>
    rw [Killed] at h ⊢
    intro i hi
    rw [shift_comm]
    exact ih (h i hi)

lemma Killed.iter {f : Table ι A} {L : ℕ} (h : Killed g v r L f)
    {i m : ℕ} (hi : i ≤ r) (hm : m ≤ L) :
    Killed g v r (L-m) ((delta (g i) (v i))^[m] f) := by
  induction m generalizing f L with
  | zero => simpa
  | succ m ih =>
    obtain _ | L := L
    · omega
    rw [Killed] at h
    rw [Function.iterate_succ_apply, Nat.succ_sub_succ_eq_sub]
    exact ih (h i hi) (by omega)

lemma compress_count {s b a d G : ℕ} (hs : 0 < s) (h : s*(d-a) ≤ b*G) (n : ℕ) :
    ∃ k w : ℕ, w ≤ G ∧ w+(d-a)*n = G*k ∧ s*k ≤ b*n+s := by
  by_cases h0 : G = 0
  · rw [h0,mul_zero] at h
    have hh := Nat.eq_zero_of_le_zero h
    have h1 := (mul_eq_zero.mp hh).resolve_left hs.ne'
    exact ⟨0,0,by omega,by simp [h1],by simp⟩
  let c := (d-a)*n
  have hp : 0 < G := Nat.pos_of_ne_zero h0
  have hdiv := Nat.mod_lt c hp
  have hr := Nat.div_add_mod c G
  have hx : s*(c/G) ≤ b*n := by
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
      _ = s*((c/G)*G) := by rw [mul_assoc]
      _ ≤ s*c := Nat.mul_le_mul_left _ (Nat.div_mul_le_self c G)
      _ = s*(d-a)*n := by rw [mul_assoc]
      _ ≤ b*G*n := Nat.mul_le_mul_right _ h
      _ = _ := by ring
  refine ⟨c/G+1,G-c%G,by omega,?_,?_⟩
  · rw [mul_add,mul_one]
    change G-c%G+c = G*(c/G)+G
    omega
  · rw [mul_add,mul_one]
    omega

/-- The box of tested monomials. b/s is the y cost of one difference. -/
def Tested (f : Table ι A) (a b s M N L : ℕ) : Prop :=
  ∀ (j : ℕ) (y : Multiset ι), j < a*L+M*N+M → s*y.card ≤ b*L+s*N → f j y = 0

/-- Compress an m-fold difference by a known direction. This is the
fractional-degree step. -/
lemma Tested.compress {f : Table ι A} {a b s M N L G t m : ℕ}
    (ht : Tested f a b s M (N+1) L) (hs : 0 < s) (hsb : s ≤ b)
    (hm : m ≤ L) (hG : G ≤ M) (h : s*(t-a) ≤ b*G)
    {w z : Multiset ι} (hw : w.card ≤ 1) (hz : z.card ≤ 1) (hp : delta G w f = 0) :
    Tested (shift (-((t-a : ℕ) : ℤ)*m) 0 ((delta t z)^[m] f)) a b s M N (L-m) := by
  intro j y hj hy
  simp only [shift, add_zero]
  apply zero_diff
  intro n hn
  obtain ⟨k,d,hd,he,hk⟩ := compress_count hs h (m-n)
  rw [← shift_many hp _ _ k]
  have hidx : (j:ℤ)+ -((t-a : ℕ) : ℤ)*m+t*n+G*k =
      ((j+(t-(t-a))*n+d : ℕ) : ℤ) := by
    have hu := congrArg (fun z : ℕ => (z:ℤ)) he
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hn] at hu
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (Nat.sub_le t a)]
    rw [← hu]
    ring
  rw [hidx]
  apply ht
  · have h1 := Nat.mul_le_mul (show t-(t-a) ≤ a by omega) hn
    rw [Nat.mul_sub] at hj
    have h2 := Nat.mul_le_mul_left a hm
    rw [mul_add,mul_one]
    omega
  · rw [Multiset.card_add,Multiset.card_add,Multiset.card_nsmul,Multiset.card_nsmul]
    have h1 : s*(n*z.card) ≤ b*n := by
      exact Nat.mul_le_mul hsb (by simpa using Nat.mul_le_mul_left n hz)
    have h2 : s*(k*w.card) ≤ s*k := by
      exact Nat.mul_le_mul_left _ (by simpa using Nat.mul_le_mul_left k hw)
    have h3 := Nat.mul_le_mul_left b hn
    have h4 := Nat.mul_le_mul_left b hm
    rw [Nat.mul_sub] at hy hk
    rw [mul_add,mul_add,mul_add s N 1,mul_one]
    omega

lemma terminal {f : Table ι A} {M a b s L : ℕ}
    (hM : 0 < M) (hp : delta M 0 f = 0)
    (hc : ∀ i : ι, ∃ t : ℕ, delta t {i} f = 0) (ht : Tested f a b s M 0 L) :
    f = 0 := by
  have hh : Function.Periodic (fun j => f j 0) (M:ℤ) := by
    intro k
    simpa [delta_apply, sub_eq_zero] using congrFun (congrFun hp k) 0
  funext k v
  change f k v = 0
  induction v using Multiset.induction_on generalizing k with
  | empty =>
    have he := hh.int_mul (k/M) (k%M)
    simp only [Int.cast_id, mul_comm (k/(M:ℤ)) (M:ℤ), Int.emod_add_mul_ediv] at he
    rw [he]
    have hl := Int.emod_nonneg k (show (M:ℤ) ≠ 0 by omega)
    have hu := Int.emod_lt_of_pos k (show 0<(M:ℤ) by omega)
    simpa [Int.toNat_of_nonneg hl] using ht (k%M).toNat 0 (by omega) (by simp)
  | cons i v ih =>
    obtain ⟨t,h⟩ := hc i
    have h1 := congrFun (congrFun h (k-t)) v
    simpa [delta_apply, add_comm v ({i} : Multiset ι), ih] using h1

/-- The order of the labels can be arbitrary. The predecessor of i
can be any earlier label k with a sufficiently long u shift. -/
structure Grid (g : ℕ → ℕ) (v : ℕ → Multiset ι) (r a b s M : ℕ) : Prop where
  spos : 0 < s
  sb : s ≤ b
  Mpos : 0 < M
  size : ∀ i ≤ r, g i ≤ M ∧ (v i).card ≤ 1
  prev : ∀ i ≤ r, g i ≤ a ∨ ∃ k < i, s*(g i-a) ≤ b*g k
  period : ∃ i ≤ r, g i = M ∧ v i = 0
  covers : ∀ j : ι, ∃ i ≤ r, v i = {j}

/-- Descend through the directions and then through their multiplicities.
Earlier directions act as the identity before each compression. -/
lemma Grid.step {a b s M : ℕ} (H : Grid g v r a b s M)
    (N i L : ℕ) (e : i+N = r+1) {f : Table ι A}
    (ho : Killed g v r L f) (ht : Tested f a b s M N L)
    (hprev : ∀ k < i, delta (g k) (v k) f = 0) : f = 0 := by
  induction N generalizing i L f with
  | zero =>
    apply terminal H.Mpos _ _ ht
    · obtain ⟨j,hj,h1,h2⟩ := H.period
      simpa [h1,h2] using hprev j (by omega)
    · intro l
      obtain ⟨j,hj,h1⟩ := H.covers l
      exact ⟨g j, by simpa [h1] using hprev j (by omega)⟩
  | succ N ih =>
    have hi : i ≤ r := by omega
    obtain ⟨G,w,hG,hw,hstep,hp⟩ : ∃ G : ℕ, ∃ w : Multiset ι,
        G ≤ M ∧ w.card ≤ 1 ∧ s*(g i-a) ≤ b*G ∧ delta G w f = 0 := by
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
        let a' : ℤ := -((g i-a : ℕ) : ℤ)*m
        apply shift_cancel a'
        apply ih (i+1) (L-m) (by omega) ((ho.iter hi hm.le).translated a' 0)
          (ht.compress H.spos H.sb hm.le hG hstep hw (H.size i hi).2 hp)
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
g(i+1) = a + floor((1+δ) g(i)) until the period M is reached. -/
theorem Grid.interpolation {a b s M L : ℕ} (H : Grid g v r a b s M)
    {f : Table ι A} (ho : Killed g v r L f)
    (ht : Tested f a b s M (r+1) L) : f = 0 :=
  H.step (r+1) 0 L (by omega) ho ht (by omega)

/-! Change of representatives and the prime-characteristic lift. -/

lemma Killed.zero (g : ℕ → ℕ) (v : ℕ → Multiset ι) (r n : ℕ) :
    Killed g v r n (0 : Table ι A) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Killed]
    intro i _
    rw [delta_zero]
    exact ih

lemma Killed.minus {f h : Table ι A} {L : ℕ}
    (hf : Killed g v r L f) (hh : Killed g v r L h) : Killed g v r L (f-h) := by
  induction L generalizing f h with
  | zero =>
    simp only [Killed] at hf hh ⊢
    rw [hf,hh,sub_zero]
  | succ L ih =>
    rw [Killed] at hf hh ⊢
    intro i hi
    rw [show delta (g i) (v i) (f-h) = delta (g i) (v i) f - delta (g i) (v i) h by
      funext k y
      simp only [delta_apply,Pi.sub_apply]
      abel]
    exact ih (hf i hi) (hh i hi)

lemma Killed.change {f : Table ι A} {M n : ℕ} {a : ℤ} {w : Multiset ι} (k : ℕ)
    (h1 : Killed g v r n (delta (a+M*k) w f)) (h2 : Killed g v r n (delta M 0 f)) :
    Killed g v r n (delta a w f) := by
  induction k with
  | zero => simpa using h1
  | succ k ih =>
    apply ih
    have H := h1.minus (h2.translated (a+M*k) w)
    have h : delta (a+M*(↑(k+1:ℕ) : ℤ)) w f -
        shift (a+M*k) w (delta M 0 f) = delta (a+M*k) w f := by
      funext j y
      simp only [Pi.sub_apply,delta_apply,shift,add_zero,Nat.cast_succ,mul_add,mul_one,
        ← add_assoc]
      abel
    exact h ▸ H

lemma Killed.reps {d : ℕ → ℕ} {f : Table ι A} {L M : ℕ}
    (h : Killed d v r L f) (hp : ∃ i ≤ r, d i = M ∧ v i = 0)
    (hc : ∀ i ≤ r, ∃ k : ℕ, d i = g i + M*k) : Killed g v r L f := by
  induction L generalizing f with
  | zero => exact h
  | succ L ih =>
    rw [Killed] at h ⊢
    intro i hi
    obtain ⟨k,hk⟩ := hc i hi
    obtain ⟨j,hj,e1,e2⟩ := hp
    apply ih
    apply Killed.change k (M:=M)
    · simpa [hk] using h i hi
    · simpa [e1,e2] using h j hj

omit [AddCommGroup A] in
lemma shift_iter (M : ℤ) (n : ℕ) (f : Table ι A) :
    (shift M 0)^[n] f = shift (M*n) 0 f := by
  induction n with
  | zero =>
    funext j y
    simp [shift]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext j y
    simp only [shift, add_zero, Nat.cast_succ, mul_add, mul_one]
    rw [add_assoc,add_comm M (M*n)]

/-- Frobenius turns q unit differences into one step of size q. -/
theorem prime_difference {K : Type*} [Field K] (q : ℕ) [Fact (Nat.Prime q)]
    [CharP K q] (M : ℕ) (f : Table ι K) :
    (delta M 0)^[q] f = delta ((M:ℤ)*q) 0 f := by
  let σ : Module.End K (Table ι K) :=
    { toFun := shift M 0, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  letI : CharP (Module.End K (Table ι K)) q :=
    charP_of_injective_ringHom (algebraMap K (Module.End K (Table ι K))).injective q
  have h := congrArg (fun t : Module.End K (Table ι K) => t f)
    (sub_pow_char_of_commute q (Commute.one_right σ))
  simp only [one_pow, LinearMap.sub_apply, Module.End.one_apply, Module.End.pow_apply] at h
  change (delta M 0)^[q] f = (shift (M:ℤ) 0)^[q] f - f at h
  rw [shift_iter] at h
  exact h

/-- W n is any system of functions of weighted degree strictly below n.
In the grid application the distinguished direction acts by translation
in x and each other direction is a simultaneous translation in x and Y. -/
structure Weighted {K : Type*} [Field K] (d : ℕ → ℕ) (v : ℕ → Multiset ι)
    (r M q : ℕ) (W : ℕ → Table ι K → Prop) : Prop where
  vanish : ∀ F, W 0 F → F = 0
  regular : ∀ i ≤ r, d i = M ∧ v i = 0 ∨
    ∀ n F, W (n+1) F → W n (delta (d i) (v i) F)
  full : ∀ n F, W n F → W (n-q) (delta ((M:ℤ)*q) 0 F)

variable {K : Type*} [Field K] {d : ℕ → ℕ} {M q : ℕ} {W : ℕ → Table ι K → Prop}

/-- At most q-1 copies of the distinguished direction are unused. -/
lemma Weighted.consume [Fact (Nat.Prime q)] [CharP K q] (H : Weighted d v r M q W)
    (L n c : ℕ) (hc : c < q) (hl : n+q ≤ L+c+1) {f : Table ι K} (hf : W n f) :
    Killed d v r L ((delta M 0)^[c] f) := by
  induction L generalizing n c f with
  | zero =>
    rw [show n=0 by omega] at hf
    rw [H.vanish _ hf, Function.iterate_fixed (delta_zero _ _)]
    exact Killed.zero _ _ _ _
  | succ L ih =>
    by_cases h0 : n = 0
    · rw [h0] at hf
      rw [H.vanish _ hf, Function.iterate_fixed (delta_zero _ _)]
      exact Killed.zero _ _ _ _
    rw [Killed]
    intro i hi
    rcases H.regular i hi with ⟨e1,e2⟩|hs
    · rw [e1,e2,← Function.iterate_succ_apply' (delta M 0) c f]
      by_cases h : c+1 < q
      · exact ih n (c+1) h (by omega) hf
      have e : c.succ=q := by omega
      rw [e,prime_difference]
      have hF := H.full _ _ hf
      by_cases hsmall : n ≤ q
      · rw [Nat.sub_eq_zero_of_le hsmall] at hF
        rw [H.vanish _ hF]
        exact Killed.zero _ _ _ _
      exact ih (n-q) 0 (by omega) (by omega) hF
    · rw [(delta_comm (d i) M (v i) 0).iterate_right c]
      obtain _ | n := n
      · contradiction
      exact ih n c hc (by omega) (hs n _ hf)

/-- Full finite interpolation criterion, allowing arbitrary representatives
of the label congruence classes. It suffices to test n+q-1 differences. -/
theorem tilted_interpolation [Fact (Nat.Prime q)] [CharP K q]
    {a b s n : ℕ} (H : Grid g v r a b s M) (HW : Weighted d v r M q W)
    (hp : ∃ i ≤ r, d i = M ∧ v i = 0)
    (hc : ∀ i ≤ r, ∃ k : ℕ, d i = g i + M*k)
    {f : Table ι K} (hf : W n f) (ht : Tested f a b s M (r+1) (n+q-1)) :
    f = 0 := by
  have hq : 0 < q := (Fact.out : Nat.Prime q).pos
  have hx : Killed d v r (n+q-1) f :=
    HW.consume (n+q-1) n 0 hq (by omega) hf
  exact H.interpolation (hx.reps hp hc) ht

/-! Transfer to the tilted grid itself. -/

def dot (V : ι → ℤ) (y : Multiset ι) : ℤ := (y.map V).sum

def expand (B : ℤ) (V : ι → ℤ) (f : Table ι A) : Table ι A :=
  fun j y => if (j-dot V y)%B = 0 then f ((j-dot V y)/B) y else 0

lemma expand_delta {B : ℤ} (hB : B ≠ 0) (V : ι → ℤ) (f : Table ι A)
    {a t : ℤ} (w : Multiset ι) (h : a = B*t+dot V w) :
    delta a w (expand B V f) = expand B V (delta t w f) := by
  funext j y
  have hw : dot V (y+w) = dot V y + dot V w := by simp [dot]
  have hi : j+a-dot V (y+w) = j-dot V y + B*t := by rw [hw,h]; ring
  simp only [delta_apply,expand,hi,Int.add_mul_emod_self_left,Int.add_mul_ediv_left _ _ hB]
  split <;> simp

lemma expand_zero {B : ℤ} (hB : B ≠ 0) (V : ι → ℤ) {f : Table ι A}
    (h : expand B V f = 0) : f = 0 := by
  funext k y
  have he := congrFun (congrFun h (B*k+dot V y)) y
  simpa [expand,Int.mul_ediv_cancel_left k hB] using he

/-- The filtration on the original (x,y) grid. Its two degree rules are
the usual rules for integer-valued polynomials with x of weight q. -/
structure Filtration (q : ℕ) (W : ℕ → Table ι K → Prop) : Prop where
  vanish : ∀ F, W 0 F → F = 0
  regular : ∀ n F, W (n+1) F → ∀ t y, W n (delta t y F)
  full : ∀ n F, W n F → W (n-q) (delta 1 0 F)

lemma Filtration.lift {V : ι → ℤ} (hB : (M:ℤ)*q ≠ 0)
    (hV : ∀ i ≤ r, d i = M ∧ v i = 0 ∨
      ∃ t : ℤ, (d i:ℤ) = M*q*t+dot V (v i))
    (hf : Filtration q W) :
    Weighted d v r M q (fun n F => ∃ f, W n f ∧ F = expand ((M:ℤ)*q) V f) := by
  constructor
  · rintro _ ⟨f,hf0,rfl⟩
    rw [hf.vanish _ hf0]
    funext j y
    simp [expand]
  · intro i hi
    rcases hV i hi with h|⟨t,ht⟩
    · exact Or.inl h
    right
    rintro n _ ⟨f,h,rfl⟩
    exact ⟨_,hf.regular n f h t (v i), expand_delta hB V f (v i) ht⟩
  · rintro n _ ⟨f,h,rfl⟩
    exact ⟨_,hf.full n f h,expand_delta hB V f 0 (by simp [dot])⟩

/-- A function of weighted degree less than n is determined by the
finite tilted simplex. Horizontal coordinates x may be negative. -/
theorem grid_vanishing [Fact (Nat.Prime q)] [CharP K q] {V : ι → ℤ}
    {a b s n : ℕ} (H : Grid g v r a b s M) (HW : Filtration q W)
    (hp : ∃ i ≤ r, d i = M ∧ v i = 0)
    (hc : ∀ i ≤ r, ∃ k : ℕ, d i = g i + M*k)
    (hV : ∀ i ≤ r, d i = M ∧ v i = 0 ∨
      ∃ t : ℤ, (d i:ℤ) = M*q*t+dot V (v i))
    {f : Table ι K} (hf : W n f)
    (ht : ∀ (x : ℤ) (y : Multiset ι),
      0 ≤ M*q*x+dot V y →
      M*q*x+dot V y < ((a*(n+q-1)+M*(r+1)+M : ℕ) : ℤ) →
      s*y.card ≤ b*(n+q-1)+s*(r+1) → f x y = 0) :
    f = 0 := by
  have hq : 0 < q := (Fact.out : Nat.Prime q).pos
  have hM := H.Mpos
  have hB : (M:ℤ)*q ≠ 0 := mul_ne_zero (by omega) (by omega)
  apply expand_zero hB V
  apply tilted_interpolation (n:=n) H (HW.lift hB hV) hp hc ⟨f,hf,rfl⟩
  intro j y hj hy
  simp only [expand]
  split
  next h =>
    have he := Int.emod_add_mul_ediv ((j:ℤ)-dot V y) ((M:ℤ)*q)
    rw [h,zero_add] at he
    apply ht _ _ _ _ hy <;> rw [he] <;> omega
  next => rfl

/-! Weighted polynomials and integer-valued reduction. -/

variable {R : Type*} [CommRing R]

/-- A coordinate is an additive form on the exponent set. Coordinates
depending on x have weight at least q. The bound n is strict. -/
inductive Poly (q : ℕ) : ℕ → Table ι R → Prop
 | zero (n : ℕ) : Poly q n 0
 | const (n : ℕ) (c : R) : Poly q (n+1) (fun _ _ => c)
 | pad {n m f} : Poly q n f → n ≤ m → Poly q m f
 | add {n f h} : Poly q n f → Poly q n h → Poly q n (f+h)
 | scale {n f} (c : R) : Poly q n f → Poly q n (fun j y => c*f j y)
 | times {n f} (w : ℕ) (X : ℤ × Multiset ι →+ R) :
    0 < w → (X (1,0) = 0 ∨ q ≤ w) → Poly q n f →
      Poly q (n+w) (fun j y => X (j,y)*f j y)

lemma Poly.degree_zero {f : Table ι R} (p : Poly q 0 f) : f = 0 := by
  generalize he : 0 = n at p
  induction p with
  | zero => rfl
  | const => omega
  | pad _ _ ih => exact ih (by omega)
  | add _ _ ih ih' => rw [ih he, ih' he, add_zero]
  | scale _ _ ih =>
    rw [ih he]
    funext j y
    simp
  | times => omega

/-- A difference lowers the weighted degree by the least weight of a
coordinate which it moves. -/
lemma Poly.lower {n e : ℕ} {f : Table ι R} (p : Poly q n f)
    (t : ℤ) (z : Multiset ι)
    (he : ∀ (w : ℕ) (X : ℤ × Multiset ι →+ R), 0 < w → (X (1,0) = 0 ∨ q ≤ w) →
      X (t,z) = 0 ∨ e ≤ w) :
    Poly q (n-e) (delta t z f) := by
  induction p with
  | zero =>
    rw [delta_zero]
    exact .zero _
  | const n c =>
    rw [show delta t z (fun _ _ => c) = (0 : Table ι R) by funext j y; simp [delta_apply]]
    exact .zero _
  | pad _ h ih => exact .pad ih (by omega)
  | @add n f h _ _ ih ih' =>
    rw [show delta t z (f+h) = delta t z f + delta t z h by
      funext j y
      simp only [delta_apply,Pi.add_apply]
      ring]
    exact .add ih ih'
  | @scale n f c _ ih =>
    rw [show delta t z (fun j y => c*f j y) = (fun j y => c*delta t z f j y) by
      funext j y
      simp only [delta_apply]
      ring]
    exact .scale c ih
  | @times n f w X hw hx hp ih =>
    have hfirst : Poly q (n+w-e) (fun j y => X (j,y)*delta t z f j y) := by
      by_cases hn : e ≤ n
      · exact .pad (.times w X hw hx ih) (by omega)
      · rw [Nat.sub_eq_zero_of_le (by omega)] at ih
        rw [ih.degree_zero]
        simp
        exact Poly.zero (q:=q) (ι:=ι) (R:=R) (n+w-e)
    have hsecond : Poly q (n+w-e)
        (fun j y => X (t,z)*(delta t z f j y + f j y)) := by
      rcases he w X hw hx with hl|hl
      · rw [hl]
        simp
        exact Poly.zero (q:=q) (ι:=ι) (R:=R) (n+w-e)
      · exact .scale _ (.add (.pad ih (by omega)) (.pad hp (by omega)))
    have eq1 : delta t z (fun j y => X (j,y)*f j y) =
        (fun j y => X (j,y)*delta t z f j y) +
          (fun j y => X (t,z)*(delta t z f j y + f j y)) := by
      funext j y
      simp only [delta_apply,Pi.add_apply,show (j+t,y+z) = (j,y)+(t,z) from rfl, map_add]
      ring
    rw [eq1]
    exact .add hfirst hsecond

def reduce (R : Type*) [CommRing R] (F : Table ι ℤ) : Table ι R :=
  fun k y => (F k y : R)

lemma reduce_delta (R : Type*) [CommRing R] (F : Table ι ℤ) (k y) :
    reduce R (delta k y F) = delta k y (reduce R F) := by
  funext j z
  simp [reduce,delta_apply]

def Reduction (R K : Type*) [CommRing R] [Field K] (q n : ℕ) (f : Table ι K) : Prop :=
  ∃ F : Table ι ℤ, Poly q n (reduce R F) ∧ f = reduce K F

/-- Reduction of integer-valued polynomials over any characteristic-zero
coefficient ring has the required filtration, in every target field. -/
theorem polynomial_filtration (R : Type*) [CommRing R] [CharZero R] (q : ℕ) :
    Filtration (ι:=ι) q (Reduction R K q) := by
  constructor
  · rintro _ ⟨F,hF,rfl⟩
    funext j y
    have hh := congrFun (congrFun hF.degree_zero j) y
    have hz : F j y = 0 := by simpa [reduce] using hh
    simp [reduce,hz]
  · rintro n _ ⟨F,hF,rfl⟩ t z
    refine ⟨delta t z F,?_,(reduce_delta K F _ _).symm⟩
    rw [reduce_delta]
    have hl := hF.lower (e:=1) t z (fun w _ hw _ => Or.inr hw)
    simpa using hl
  · rintro n _ ⟨F,hF,rfl⟩
    refine ⟨delta 1 0 F,?_,(reduce_delta K F _ _).symm⟩
    rw [reduce_delta]
    exact hF.lower 1 0 (fun _ _ _ h => h)

/-- The finite rational interpolation theorem for integer-valued
polynomials. Divide all values by q repeatedly to avoid choosing a
primitive representative. The result is equality of functions. -/
theorem integer_grid_vanishing {R0 : Type*} [Field R0] [CharZero R0]
    [Fact (Nat.Prime q)] {V : ι → ℤ}
    {a b s n : ℕ} (H : Grid g v r a b s M)
    (hp : ∃ i ≤ r, d i = M ∧ v i = 0)
    (hc : ∀ i ≤ r, ∃ k : ℕ, d i = g i + M*k)
    (hV : ∀ i ≤ r, d i = M ∧ v i = 0 ∨
      ∃ t : ℤ, (d i:ℤ) = M*q*t+dot V (v i))
    {F : Table ι ℤ} (hf : Poly q n (reduce R0 F))
    (ht : ∀ (x : ℤ) (y : Multiset ι),
      0 ≤ M*q*x+dot V y →
      M*q*x+dot V y < ((a*(n+q-1)+M*(r+1)+M : ℕ) : ℤ) →
      s*y.card ≤ b*(n+q-1)+s*(r+1) → F x y = 0) :
    F = 0 := by
  have hprime := Fact.out (p:=Nat.Prime q)
  have hlo : (q:R0) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
  have hdiv : ∀ k : ℕ, ∀ x y, (q:ℤ)^k ∣ F x y := by
    intro k
    induction k generalizing F with
    | zero => simp
    | succ k ih =>
      have hz : reduce (ZMod q) F = 0 := by
        apply grid_vanishing (K:=ZMod q) (q:=q) (n:=n) H (polynomial_filtration R0 q) hp hc hV ⟨F,hf,rfl⟩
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
