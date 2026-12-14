-- Leave the diagram of sheaves in its original presentation on input.
-- Compare the two ways of taking derived sections before specializing.
private def hyperMap {A J : Type*} [Category* A] [Category* J]
    (S : DiffSpace.SheafTheory) (X : A ⥤ DiffSpace) (G : J ⥤ A) {B : Jᵒᵖ ⥤ Cx}
    (co : Cx.NatX B (S.coeffs (G ⋙ X)).Rsections) :
    Cx.NatX B (G.op ⋙ S.hyper.eval X) := co

set_option maxHeartbeats 2400000 in
private theorem outcome_hyper {A J : Type*} [Category* A] [Category* J]
    (S : DiffSpace.SheafTheory) {X : A ⥤ DiffSpace} {Y : J ⥤ DiffSpace} {G : J ⥤ A}
    (η : G ⋙ X ⟶ Y) {I : Integrator Jᵒᵖ} {B : Jᵒᵖ ⥤ Cx}
    (co : Cx.NatX B (S.coeffs (G ⋙ X)).Rsections) (c : Cx.NatX B B) (t : FilTest B)
    (h : Outcome I (S.nat η).rg (fun p => ((S.coeffs Y).cut p).ι.rg) co c t) :
    Outcome I
      (show Cx.NatX (S.hyper.eval Y) (G.op ⋙ S.hyper.eval X) from S.hyper.nat η)
      (fun p => (S.cut p).ι.hyper.eval Y) (hyperMap S X G co) c t := h

variable [LogPurity] (I : Integrator (SNC K)ᵒᵖ)

section

attribute [local irreducible] L H R log u b co σ c

private theorem raw :
    Outcome I (log s).rg (fun p => ((L s).cut p).ι.rg)
      (co s).rg (c s).rg ((j s).weightTest (B s)) where
  inj_F := (pure s).injective_cut I
  inj_W := (pure s).injective_weight I
  identify {_} _ _ {n} e κ {_ _ _} hw hp hk hq := by
    refine (pure s).identify I e κ hw ?_ hk hq
    intro p x z g
    refine hp p x z ?_
    have hi : Injective (I.hmap (u s).rg n) := (I.qiso (u_qiso s) n).1
    rw [a, Coeffs.Arrow.rg_comp, Coeffs.Hom.rg_arrow, ← u_co,
      Coeffs.Hom.rg_comp, I.hmap_comp, I.hmap_comp] at g
    exact hi g

end

def conjugate : Cx.NatX ((anSites s).constants ℂ).Rsections
    ((anSites s).constants ℂ).Rsections :=
  (Coeffs.Hom.const (anSites s) (Cx.single.map 0 (starRingEnd ℂ).toAddMonoidHom)).rg

-- Name both sides of the comparison at the same functor type before
-- transporting the five arguments of Outcome.
set_option maxHeartbeats 850000 in
private def co_mid : Cx.NatX ((B s).Rsections) ((openF _).op ⋙ Hol s) :=
  hyperMap deRham (holSpaces s) (SnPair.openF (Sp K)) (co s).rg

set_option maxHeartbeats 850000 in
private def co_fin : Cx.NatX ((B s).Rsections) ((openF _).op ⋙ Hol s) :=
  restrictMap (toHol s)

section
omit [LogPurity]

private theorem replace_maps {J : Type*} [Category* J] {I : Integrator J}
    {L H B : J ⥤ Cx} {F : ℤ → J ⥤ Cx}
    (log : Cx.NatX L H) (inc : ∀ p, Cx.NatX (F p) L)
    {co co' : Cx.NatX B H} {c c' : Cx.NatX B B} {t t' : FilTest B}
    (eco : co = co') (ec : c = c') (et : t = t')
    (h : Outcome I log inc co c t) : Outcome I log inc co' c' t' := by
  subst co' c' t'
  exact h

set_option maxHeartbeats 2400000 in
private lemma co_rg : co_mid s = co_fin s := rfl

private lemma c_rg : (c s).rg = restrictMap (conjugate s) :=
  Coeffs.Hom.rg_pre (Coeffs.Hom.const (anSites s)
    (Cx.single.map 0 (starRingEnd ℂ).toAddMonoidHom)) (openF _)

private lemma weight_test :
    (j s).weightTest (B s) = snTest ((anSites s).constants ℂ) := rfl

end

set_option maxHeartbeats 850000 in
private theorem display_raw :
    Outcome I (LogHolOpen s) (LogHolinc s)
      (co_mid s) (c s).rg ((j s).weightTest (B s)) :=
  outcome_hyper deRham (G := SnPair.openF (Sp K)) (X := holSpaces s)
    (Y := logHolSpaces s) (spacesOpenHol s) (co s).rg (c s).rg
    ((j s).weightTest (B s)) (raw s I)

set_option maxHeartbeats 850000 in
theorem outcome :
    Outcome I (LogHolOpen s) (LogHolinc s)
      (restrictMap (toHol s)) (restrictMap (conjugate s)) (snTest ((anSites s).constants ℂ)) :=
  replace_maps (LogHolOpen s) (LogHolinc s) (co_rg s) (c_rg s) (weight_test s)
    (display_raw s I)
