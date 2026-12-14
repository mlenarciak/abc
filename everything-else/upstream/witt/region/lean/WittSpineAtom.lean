import WittSpineSplit

/-! # Splitting scalar powers into terms with simultaneous degree bounds -/

noncomputable section
namespace ABCHeight.WittArc.Spine

open Mesh Finset WittVector MvPolynomial
variable {k : Type*} [Field k] {p d i j H s n m u v a b g : ℕ}
    [Fact p.Prime] [CharP k p] [Infinite k]

omit [CharP k p] [Infinite k] in
lemma Span.shift {L : ℕ} (h : Span k p L g a b 0 0)
    (hH : L ≤ H) (hu : u+a ≤ n) (hv : v+b ≤ m) : Span k p H g n m u v := by
  obtain ⟨A,B,hA,hB,he⟩ := h
  exact ⟨A,B,from_box (hA.box.extend hH) hu,from_box (hB.box.extend hH) hv,he⟩

lemma basic (hij : i+j ≤ d+1) :
    Span k p (d+1) ((i+j)*p^d) (i*p^d) (j*p^d) 0 0 := by
  obtain ⟨U,V,hU,hV,hUV⟩ := separate (k := k) (p := p) (L := d+1) (d := d) hij
  refine ⟨_,_,from_box (hU d) (by omega),from_box (hV d) (by omega),?_⟩
  intro Z T he
  let A := readAt U Z.coeff
  let B := readAt V T.coeff
  have H (s : ℕ) (hs : s ≤ d) :
      (A-B).coeff s = (Z^i*(-T)^j * (p : WittVector p k)^d).coeff s :=
    congrArg (fun W : TruncatedWittVector p (d+1) k => W.coeff ⟨s,by omega⟩) (hUV Z T he)
  have hz : ∀ s < d, (A-B).coeff s = 0 := by
    intro s hs
    rw [H s hs.le]
    exact mul_pow_charP_coeff_zero _ hs
  change A.coeff d - B.coeff d = _
  rw [← sub_coeff_eq A B d (low_eq_of_sub_zero _ _ _ hz),H d le_rfl]
  have hw := mul_pow_charP_coeff_succ (Z^i*(-T)^j) (m := 0) (n := d)
  rw [zero_add] at hw
  have hc : (Z^i*(-T)^j).coeff 0 = Z.coeff 0^(i+j) := by
    change (constantCoeff : WittVector p k →+* k) (Z^i*(-T)^j) = _
    rw [map_mul,map_pow,map_pow]
    change Z.coeff 0^i * (-T).coeff 0^j = _
    rw [same_zero Z T he,pow_add]
  rw [hw,hc,← pow_mul]

lemma basicEnds (hs : 0 < s) (hd : s ≤ d+1) (hH : d+1 ≤ H) (i : ℕ) :
    ∃ A B : MP k, i ≤ s →
      Box H p (i*p^d) A ∧ Box H p ((s-i)*p^d) B ∧
      (i=0 → A=0) ∧ (i=s → B=0) ∧
      ∀ Z T : WittVector p k, Z + T + p*Z*T = 0 →
        MvPolynomial.eval Z.coeff A - MvPolynomial.eval T.coeff B = Z.coeff 0 ^ (s*p^d) := by
  by_cases hi : s < i
  · exact ⟨0,0,fun h => (hi.not_ge h).elim⟩
  have hz := Mesh.Box.var (k := k) p (show 0 < H by omega)
  rw [pow_zero] at hz
  by_cases h0 : i=0
  · subst i
    have hc : Box H p 1 (-X 0 : MP k) := by simpa using (Box.zero p _).sub hz
    have hw := hc.pow (s*p^d)
    rw [one_mul] at hw
    have hw' : Box H p (s*p^d) (-((-X 0)^(s*p^d)) : MP k) := by simpa using (Box.zero p _).sub hw
    refine ⟨0,_,fun _ => ⟨Box.zero p _,hw',fun _ => rfl,fun h => (hs.ne h).elim,?_⟩⟩
    intro Z T he
    rw [map_zero,map_neg,map_pow,map_neg,eval_X,zero_sub,neg_neg,← same_zero Z T he,
      show (-T).coeff 0 = -T.coeff 0 from map_neg (constantCoeff : WittVector p k →+* k) T]
  by_cases h1 : i=s
  · subst i
    have hw := hz.pow (s*p^d)
    rw [one_mul] at hw
    refine ⟨_,0,fun _ => ⟨hw,Box.zero p _,fun h => (h0 h).elim,fun _ => rfl,?_⟩⟩
    intro Z T he
    rw [map_pow,eval_X,map_zero,sub_zero]
  have hw := basic (k := k) (p := p) (d := d) (i := i) (j := s-i) (by omega)
  rw [Nat.add_sub_of_le (by omega : i ≤ s)] at hw
  obtain ⟨A,B,hA,hB,hAB⟩ := hw
  exact ⟨A,B,fun _ => ⟨hA.box.extend hH,hB.box.extend hH,
    fun h => (h0 h).elim,fun h => (h1 h).elim,hAB⟩⟩

end ABCHeight.WittArc.Spine
