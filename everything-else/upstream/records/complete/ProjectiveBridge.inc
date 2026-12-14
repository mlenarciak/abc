section
set_option maxHeartbeats 1200000

-- Specialize the comparison through the underlying sheaf theory, as for
-- snView_input_heq in Deep/Absolute/ComparisonProof.lean.
private lemma differentialView_heq {I : Type*} [Category* I]
    (G : J ⥤ I) (S : DiffSpace.SheafTheory) (F : I ⥤ DiffSpace)
    (x : ((S.coeffs F).pre G).hcell Y i) :
    HEq (show H G Y i (S.hyper.eval F) from view G Y i (S.coeffs F) x) x :=
  HEq.rfl

private lemma snView_input_heq (x : (coeffs (X ⋙ snF p)).hcell Y i) :
    HEq (snView X Y i x) x :=
  differentialView_heq Y i X DiffSpace.deRham (LogFam.spaces (snF p)) x

private lemma openView_input_heq (x : (coeffs (openUnits Z)).hcell Y i) :
    HEq (openView Z Y i x) x :=
  differentialView_heq Y i Z DiffSpace.deRham (LogFam.spaces (ofSFT (Sp (Qpbar p)))) x

private lemma dr_heq {I : Type*} [Category* I] {S T : LogSch}
    {A : I ⥤ LogFam S} {B : I ⥤ LogFam T} {u : S ⟶ T}
    (f : DMap A B u) : HEq f.dr f.coeffArrow.rg :=
  heq_of_eq f.dr_eq

private lemma map_heq {I : Type*} [Category* I]
    (D : J ⥤ I) {P P' Q Q' : Iᵒᵖ ⥤ Cx}
    (a : P = P') (b : Q = Q') {u : Cx.NatX P Q} {v : Cx.NatX P' Q'}
    (h : HEq u v) {x : H D Y i P} {y : H D Y i P'} (e : HEq x y) :
    HEq (map D Y i u x) (map D Y i v y) := by
  subst P' Q'
  have hu := eq_of_heq h
  have hx := eq_of_heq e
  subst v y
  rfl

private lemma view_change {I K : Type*} [Category* I] [Category* K]
    (D : J ⥤ I) (G : I ⥤ K) {S : Sites I} {T : Sites K} {P : Coeffs S} {Q : Coeffs T}
    {P' : Iᵒᵖ ⥤ Cx} {Q' : Kᵒᵖ ⥤ Cx} (a : P.Rsections = P') (b : Q.Rsections = Q')
    (f : P.Arrow (Q.pre G)) (v : Cx.NatX P' (G.op ⋙ Q')) (h : HEq f.rg v)
    (x : (P.pre D).hcell Y i) (y : H D Y i P') (e : HEq x y) :
    HEq ((f.pre D).hcell Y i x) (map D Y i v y) :=
  have u : HEq (view D Y i P x) x := HEq.rfl
  have w : HEq (view (D ⋙ G) Y i Q ((f.pre D).hcell Y i x)) ((f.pre D).hcell Y i x) := HEq.rfl
  w.symm.trans ((heq_of_eq (view_over D Y i G (Q := Q) f x)).trans
    (map_heq Y i D a (congrArg (fun A => G.op ⋙ A) b) h (u.trans e)))

private lemma chart_change {I K : Type*} [Category* I] [Category* K] {S : LogSch}
    (D : J ⥤ I) (G : I ⥤ K) (A : K ⥤ LogFam S) (B : I ⥤ LogFam S) (u : G ⋙ A ⟶ B)
    (x : (coeffs (D ⋙ B)).hcell Y i) (y : H D Y i (DR B))
    (e : HEq x y) :
    HEq ((DMap.ofHom (Functor.whiskerLeft D u)).coeffArrow.hcell Y i x)
      (map D Y i (Q := G.op ⋙ DR A) (DMap.ofHom u).dr y) :=
  view_change Y i D G (P := coeffs B) (Q := coeffs A)
    (DR_eq _).symm (DR_eq _).symm (DMap.ofHom u).coeffArrow (DMap.ofHom u).dr
    (dr_heq (DMap.ofHom u)).symm x y e
end

set_option maxHeartbeats 1200000 in
lemma openView_snJ (x) :
    openView (X ⋙ openF p) Y i ((DMap.ofHom (snJ X)).coeffArrow.hcell Y i x) =
      map X Y i (LogOpen (Qpbar p)) (snView X Y i x) :=
  eq_of_heq ((openView_input_heq (X ⋙ openF p) Y i _).trans
    (chart_change Y i X (openF p) (ofSFT _) (snF p) (SnPair.logJNat _)
      x (snView X Y i x) (snView_input_heq Y i X x).symm))
