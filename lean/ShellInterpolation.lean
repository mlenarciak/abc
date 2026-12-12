import TriangularInterpolation

/-!
A shell inside the tilted triangular interpolation grid.
The variable represented by none is the exponent m of the reference
coefficient. The other exponents form a multiset of labels.
-/

namespace FractionalInterpolation

variable {ι A : Type*} [AddCommGroup A]

def shellG (g : ℕ → ℕ) : ℕ → ℕ
 | 0 => 0
 | i+1 => g i

def shellV (v : ℕ → Multiset ι) : ℕ → Multiset (Option ι)
 | 0 => {none}
 | i+1 => (v i).map some

omit [AddCommGroup A] in
def firstSlice (f : Table (Option ι) A) : Table ι A :=
  fun j y => f j (y.map some)

lemma split_shell (y : Multiset (Option ι)) :
    ∃ z : Multiset ι, ∃ m : ℕ, y = z.map some + m • ({none} : Multiset (Option ι)) := by
  induction y using Multiset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @cons a y ih =>
    obtain ⟨z,m,rfl⟩ := ih
    rcases a with _|a
    · exact ⟨z,m+1,by
        rw [succ_nsmul,← add_assoc,add_comm _ ({none} : Multiset (Option ι)),
          Multiset.singleton_add]⟩
    · exact ⟨a ::ₘ z,m,by simp⟩

variable {g : ℕ → ℕ} {v : ℕ → Multiset ι} {r : ℕ}

lemma Killed.first_slice {L : ℕ} {f : Table (Option ι) A}
    (h : Killed (shellG g) (shellV v) (r+1) L f) :
    Killed g v r L (firstSlice f) := by
  induction L generalizing f with
  | zero =>
    rw [Killed] at h ⊢
    rw [h]
    rfl
  | succ L ih =>
    rw [Killed] at h ⊢
    intro i hi
    have hh := ih (h (i+1) (by omega))
    rw [show delta (g i) (v i) (firstSlice f) =
      firstSlice (delta (shellG g (i+1)) (shellV v (i+1)) f) by
        funext j y
        simp [firstSlice,delta_apply,shellG,shellV]]
    exact hh

/-- Enough room to shift every compressed test by floor(j/M)+1. -/
lemma shell_room {s b a M R L J T K : ℕ}
    (hs : 0 < s) (hM : 0 < M) (hsb : s ≤ b)
    (h1 : a*L+M*R+M ≤ (T+1-J)*M)
    (h2 : b*M*L+s*M*(R+2) ≤ s*M*K)
    {k j n : ℕ} (hk : k < J) (hL : k ≤ L)
    (hj : j < a*(L-k)+M*R+M)
    (hn : s*M*n+s*j ≤ b*M*(L-k)+s*M*(R+1)) :
    ∃ m : ℕ, j ≤ m*M ∧ m+k ≤ T ∧ n+(m+k) ≤ K := by
  refine ⟨j/M+1, ?_, ?_, ?_⟩
  · have h := Nat.mod_lt j hM
    have e := Nat.div_add_mod j M
    rw [add_mul,one_mul,mul_comm (j/M)]
    omega
  · have hx : j/M < T+1-J := by
      apply (Nat.div_lt_iff_lt_mul hM).mpr
      exact hj.trans_le <| le_trans
        (Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.mul_le_mul_left a (Nat.sub_le L k)) _) _) h1
    have hx0 : 0 < T+1-J := Nat.zero_lt_of_lt hx
    omega
  · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hs hM)
    have hkv : s*M*k ≤ b*M*k :=
      Nat.mul_le_mul_right k (Nat.mul_le_mul_right M hsb)
    have hm : s*M*(j/M) ≤ s*j := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_div_le j M)
    have hkl := Nat.mul_le_mul_left (b*M) hL
    rw [Nat.mul_sub] at hn
    rw [show R+2 = R+1+1 by omega,mul_add (s*M) (R+1) 1,mul_one] at h2
    rw [mul_add,mul_add,mul_add,mul_one]
    omega

/-- The extra cut in the m-direction is a joint degree cut in x,m
after the finite characteristic lift. -/
theorem Triangle.shell {a b s M L J T K : ℕ} (H : Triangle g v r a b s M)
    {f : Table (Option ι) A}
    (ho : Killed (shellG g) (shellV v) (r+1) L f)
    (htop : (delta 0 ({none} : Multiset (Option ι)))^[J] f = 0)
    (hJ : J ≤ L)
    (h1 : a*L+M*(r+1)+M ≤ (T+1-J)*M)
    (h2 : b*M*L+s*M*((r+1)+2) ≤ s*M*K)
    (ht : ∀ (j : ℕ) (y : Multiset ι) (m : ℕ), j ≤ m*M → m ≤ T →
      y.card + m ≤ K → j < a*L+M*(r+1)+M →
      f (-j) (y.map some + m • ({none} : Multiset (Option ι))) = 0) : f = 0 := by
  let d := delta 0 ({none} : Multiset (Option ι)) (A:=A)
  have h : ∀ k ≤ J, d^[k] f = 0 := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self => exact htop
    | of_succ k hk hnext =>
      have hkL : k ≤ L := by omega
      rw [Function.iterate_succ_apply'] at hnext
      have hslice : firstSlice (d^[k] f) = 0 := by
        apply H.interpolation (L:=L-k) (Killed.first_slice (by
          simpa [shellG,shellV,d] using ho.iter (i:=0) (Nat.zero_le _) hkL))
        intro j y hj hy
        obtain ⟨m,hm,hT,hK⟩ :=
          shell_room H.spos H.Mpos H.sb h1 h2 hk hkL hj hy
        have hshift := shift_many hnext (-(j:ℤ)) (y.map some) m
        rw [zero_mul,add_zero] at hshift
        unfold firstSlice
        rw [← hshift]
        apply zero_diff
        intro i hi
        rw [zero_mul,add_zero,add_assoc,← add_smul]
        exact ht _ _ _ (hm.trans (Nat.mul_le_mul_right M (by omega))) (by omega)
          (by omega) (hj.trans_le (Nat.add_le_add_right
            (Nat.add_le_add_right (Nat.mul_le_mul_left a (Nat.sub_le L k)) _) _))
      funext j Y
      obtain ⟨y,m,rfl⟩ := split_shell Y
      have hshift := shift_many hnext j (y.map some) m
      rw [zero_mul,add_zero] at hshift
      rw [hshift]
      exact congrFun (congrFun hslice j) y
  exact h 0 (Nat.zero_le _)


def slot (f : Table (Option ι) A) (y : Multiset (Option ι)) : Table Unit A :=
  fun x m => f x (y + m.card • {none})

variable {R : Type*} [Field R] {M q : ℕ}

def joint (W : ℕ → Table Unit R → Prop) (n : ℕ) (f : Table (Option ι) R) : Prop :=
  ∀ y, W n (slot f y)

def pairV (ι : Type*) : ℕ → Multiset (Option ι)
 | 0 => {none}
 | _+1 => 0

def pairG (a M : ℕ) : ℕ → ℕ
 | 0 => a
 | _+1 => M

lemma Filtration.joint_lift {V : Option ι → ℤ}
    {W : ℕ → Table Unit R → Prop} {a : ℕ} (hB : (M:ℤ)*q ≠ 0)
    (hV : ∃ t : ℤ, (a : ℤ) = M*q*t+dot V {none})
    (hw : Filtration q W) :
    Weighted (pairG a M) (pairV ι) 1 M q
      (fun n (F : Table (Option ι) R) =>
        ∃ f, joint W n f ∧ F = expand ((M:ℤ)*q) V f) := by
  constructor
  · rintro _ ⟨f,hf,rfl⟩
    have h : f = 0 := by
      funext j y
      simpa [slot] using congrFun (congrFun (hw.vanish _ (hf y)) j) 0
    rw [h]
    funext j y
    simp [expand]
  · intro i _
    cases i with
    | succ i => exact Or.inl ⟨rfl,rfl⟩
    | zero =>
      obtain ⟨t,ht⟩ := hV
      right
      rintro n _ ⟨f,hf,rfl⟩
      refine ⟨delta t {none} f,?_,expand_delta hB V f {none} ht⟩
      intro y
      have hh := hw.regular _ _ (hf y) t {()}
      have he : slot (delta t {none} f) y = delta t {()} (slot f y) := by
        funext x m
        simp [slot,delta_apply,succ_nsmul,add_assoc]
      rw [he]
      exact hh
  · rintro n _ ⟨f,hf,rfl⟩
    refine ⟨delta 1 0 f,?_,expand_delta hB V f 0 (by simp [dot])⟩
    intro y
    have he : slot (delta 1 0 f) y = delta 1 0 (slot f y) := by
      funext x m
      simp [slot,delta_apply]
    rw [he]
    exact hw.full _ _ (hf y)

lemma joint_top [Fact (Nat.Prime q)] [CharP R q]
    {V : Option ι → ℤ} {W : ℕ → Table Unit R → Prop} {a n : ℕ}
    (hB : (M:ℤ)*q ≠ 0)
    (hV : ∃ t : ℤ, (a : ℤ) = M*q*t+dot V {none})
    (ha : ∃ k : ℕ, a = M*k)
    (hw : Filtration q W) {f : Table (Option ι) R}
    (hf : joint W n f) (offset : ℤ) :
    (delta 0 ({none} : Multiset (Option ι)))^[n+q-1]
      (mirror (shift offset 0 (expand ((M:ℤ)*q) V f))) = 0 := by
  have hq : 0 < q := (Fact.out : Nat.Prime q).pos
  have hx : Killed (pairG a M) (pairV ι) 1 (n+q-1) (expand ((M:ℤ)*q) V f) :=
    (hw.joint_lift hB hV).consume (n+q-1) n 0 hq (by omega) ⟨f,hf,rfl⟩
  have ht : Killed (pairG 0 M) (pairV ι) 1 (n+q-1)
      (mirror (shift offset 0 (expand ((M:ℤ)*q) V f))) := by
    apply (hx.translated offset 0).reflect (M:=M) ⟨1,by omega,rfl,rfl⟩
    intro i _
    cases i with
    | zero => simpa [pairG] using ha
    | succ i => exact ⟨2,by simp [pairG,mul_two]⟩
  have hh := ht.iter (i:=0) (by omega) (le_refl (n+q-1))
  rw [Nat.sub_self,Killed] at hh
  exact hh

/-- The finite shell test. The coefficient of the reference exponent
in the tilted slope need only be divisible by M, not by M*q. -/
def ShellTest (V : Option ι → ℤ) (offset : ℤ)
    (M q T K U : ℕ) (f : Table (Option ι) A) : Prop :=
  ∀ (x : ℤ) (y : Multiset ι) (m j : ℕ),
    let Y := y.map some + m • ({none} : Multiset (Option ι))
    (j:ℤ) = M*q*x+dot V Y+offset →
      j ≤ m*M → m ≤ T → y.card + m ≤ K → j < U → f x Y = 0

theorem shell_vanishing [Fact (Nat.Prime q)] [CharP R q]
    {d : ℕ → ℕ} {V : Option ι → ℤ} {offset : ℤ}
    {W : ℕ → Table (Option ι) R → Prop} {W' : ℕ → Table Unit R → Prop}
    {a b s T K n n' : ℕ} (H : Triangle g v r a b s M)
    (hw : Filtration q W) (hw' : Filtration q W')
    (hp : ∃ i ≤ r+1, d i = M ∧ shellV v i = 0)
    (hc : ∀ i ≤ r+1, ∃ k : ℕ, d i + shellG g i = M*k)
    (hV : ∀ i ≤ r+1, d i = M ∧ shellV v i = 0 ∨
      ∃ t : ℤ, (d i:ℤ) = M*q*t+dot V (shellV v i))
    {f : Table (Option ι) R} (hf : W n f) (hf' : joint W' n' f)
    (hn : n' ≤ n)
    (h1 : a*(n+q-1)+M*(r+1)+M ≤ (T+1-(n'+q-1))*M)
    (h2 : b*M*(n+q-1)+s*M*((r+1)+2) ≤ s*M*K)
    (ht : ShellTest V offset M q T K (a*(n+q-1)+M*(r+1)+M) f) : f = 0 := by
  have hq : 0 < q := (Fact.out : Nat.Prime q).pos
  have hM := H.Mpos
  have hB : (M:ℤ)*q ≠ 0 := mul_ne_zero (by omega) (by omega)
  apply expand_zero hB V
  apply shift_cancel (-offset)
  have hx : Killed d (shellV v) (r+1) (n+q-1) (expand ((M:ℤ)*q) V f) :=
    (hw.lift hB hV).consume (n+q-1) n 0 hq (by omega) ⟨f,hf,rfl⟩
  have he0 : ∃ t : ℤ, (d 0:ℤ) = M*q*t+dot V {none} := by
    simpa [shellV] using hV 0 (Nat.zero_le _)
  have he1 : ∃ k : ℕ, d 0 = M*k := by
    simpa [shellG] using hc 0 (Nat.zero_le _)
  have hm : mirror (shift (-offset) 0 (expand ((M:ℤ)*q) V f)) = 0 := by
    apply H.shell ((hx.translated (-offset) 0).reflect hp hc)
      (joint_top hB he0 he1 hw' hf' (-offset)) (by omega) h1 h2
    intro j y m hj hT hK hU
    let Y := y.map some + m • ({none} : Multiset (Option ι))
    simp only [mirror,neg_neg,shift,add_zero,expand]
    split
    next h =>
      have he := Int.emod_add_mul_ediv ((j:ℤ)+ -offset-dot V Y) ((M:ℤ)*q)
      change ((j:ℤ)+ -offset-dot V Y)%((M:ℤ)*q) = 0 at h
      rw [h,zero_add] at he
      apply ht _ y m j _ hj hT hK hU
      rw [he]
      unfold Y
      omega
    next => rfl
  funext j y
  simpa [mirror] using congrFun (congrFun hm (-j)) y

/-- The two degree restrictions used in the shell interpolation lemma.
The joint degree controls x and the reference exponent for each fixed
choice of all other exponents. The affine offset is arbitrary. -/
theorem integer_shell_vanishing {R0 : Type*} [Field R0] [CharZero R0]
    [Fact (Nat.Prime q)]
    {d : ℕ → ℕ} {V : Option ι → ℤ} {offset : ℤ}
    {a b s T K n n' : ℕ} (H : Triangle g v r a b s M)
    (hp : ∃ i ≤ r+1, d i = M ∧ shellV v i = 0)
    (hc : ∀ i ≤ r+1, ∃ k : ℕ, d i + shellG g i = M*k)
    (hV : ∀ i ≤ r+1, d i = M ∧ shellV v i = 0 ∨
      ∃ t : ℤ, (d i:ℤ) = M*q*t+dot V (shellV v i))
    {F : Table (Option ι) ℤ} (hf : Poly q n (reduce R0 F))
    (hf' : ∀ y, Poly q n' (reduce R0 (slot F y)))
    (hn : n' ≤ n)
    (h1 : a*(n+q-1)+M*(r+1)+M ≤ (T+1-(n'+q-1))*M)
    (h2 : b*M*(n+q-1)+s*M*((r+1)+2) ≤ s*M*K)
    (ht : ShellTest V offset M q T K (a*(n+q-1)+M*(r+1)+M) F) : F = 0 := by
  have hprime := Fact.out (p:=Nat.Prime q)
  have hlo : (q:R0) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
  have hdiv : ∀ k : ℕ, ∀ x y, (q:ℤ)^k ∣ F x y := by
    intro k
    induction k generalizing F with
    | zero => simp
    | succ k ih =>
      have hz : reduce (ZMod q) F = 0 := by
        apply shell_vanishing (R:=ZMod q) (q:=q) (n:=n) (n':=n') (offset:=offset)
          H (polynomial_filtration R0 q) (polynomial_filtration R0 q) hp hc hV
          ⟨F,hf,rfl⟩ (fun y => ⟨slot F y,hf' y,rfl⟩) hn h1 h2
        intro x y m j Y h0 ha hb hK hU
        have hh : F x Y = 0 := ht x y m j h0 ha hb hK hU
        simp [reduce,hh]
      have hq : ∀ x y, (q:ℤ) ∣ F x y := by
        intro x y
        exact (CharP.intCast_eq_zero_iff (ZMod q) q _).mp (congrFun (congrFun hz x) y)
      let F' : Table (Option ι) ℤ := fun x y => F x y / q
      have he : ∀ x y, F' x y * q = F x y := fun x y => Int.ediv_mul_cancel (hq x y)
      have hd : Poly q n (reduce R0 F') := by
        have eq : reduce R0 F' = fun x y => (q:R0)⁻¹ * reduce R0 F x y := by
          funext x y
          simp only [reduce]
          rw [← he x y,Int.cast_mul,Int.cast_natCast,mul_comm _ (q:R0),
             inv_mul_cancel_left₀ hlo]
        rw [eq]
        exact .scale _ hf
      have hd' : ∀ y, Poly q n' (reduce R0 (slot F' y)) := by
        intro y
        have eq : reduce R0 (slot F' y) =
            fun x m => (q:R0)⁻¹ * reduce R0 (slot F y) x m := by
          funext x m
          simp only [reduce,slot]
          rw [← he x _,Int.cast_mul,Int.cast_natCast,mul_comm _ (q:R0),
             inv_mul_cancel_left₀ hlo]
        rw [eq]
        exact .scale _ (hf' y)
      have hi := ih hd hd' (by
        intro x y m j Y h0 ha hb hK hU
        have hh : F x Y = 0 := ht x y m j h0 ha hb hK hU
        simp [F',hh])
      intro x y
      rw [pow_succ,← he x y]
      exact mul_dvd_mul_right (hi x y) _
  funext x y
  change F x y = 0
  by_contra hn
  have h := Int.natAbs_dvd_natAbs.mpr (hdiv (F x y).natAbs x y)
  rw [Int.natAbs_pow,Int.natAbs_natCast] at h
  exact (not_le_of_gt (Nat.lt_pow_self hprime.one_lt)) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) h)

/-- The affine version used on a thin slice of the exponential rows. -/
theorem integer_affine_grid_vanishing {R0 : Type*} [Field R0] [CharZero R0]
    [Fact (Nat.Prime q)] {V : ι → ℤ} {offset : ℤ} {d : ℕ → ℕ}
    {a b s n : ℕ} (H : Grid g v r a b s M)
    (hp : ∃ i ≤ r, d i = M ∧ v i = 0)
    (hc : ∀ i ≤ r, ∃ k : ℕ, d i = g i + M*k)
    (hV : ∀ i ≤ r, d i = M ∧ v i = 0 ∨
      ∃ t : ℤ, (d i:ℤ) = M*q*t+dot V (v i))
    {F : Table ι ℤ} (hf : Poly q n (reduce R0 F))
    (ht : ∀ (x : ℤ) (y : Multiset ι),
      0 ≤ M*q*x+dot V y+offset →
      M*q*x+dot V y+offset < ((a*(n+q-1)+M*(r+1)+M : ℕ) : ℤ) →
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
        have hq : 0 < q := hprime.pos
        have hM := H.Mpos
        have hB : (M:ℤ)*q ≠ 0 := mul_ne_zero (by omega) (by omega)
        apply expand_zero hB V
        apply shift_cancel (-offset)
        have hw := (polynomial_filtration (K:=ZMod q) R0 q).lift hB hV
        have hx : Killed d v r (n+q-1) (expand ((M:ℤ)*q) V (reduce (ZMod q) F)) :=
          hw.consume (n+q-1) n 0 hq (by omega) ⟨_,⟨F,hf,rfl⟩,rfl⟩
        apply H.interpolation ((hx.translated (-offset) 0).reps hp hc)
        intro j y hj hy
        simp only [shift,add_zero,expand]
        split
        next h =>
          have he := Int.emod_add_mul_ediv ((j:ℤ)+ -offset-dot V y) ((M:ℤ)*q)
          rw [h,zero_add] at he
          suffices h0 : F (((j:ℤ)+ -offset-dot V y)/((M:ℤ)*q)) y = 0 by
            simp [reduce,h0]
          apply ht _ _ _ _ hy <;> rw [he] <;> omega
        next => rfl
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
