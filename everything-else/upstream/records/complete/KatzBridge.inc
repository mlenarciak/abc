section

-- Split the comparison into changes of coefficients and reindexing. Comparing
-- the composites directly forces a large definitional equality in the kernel.
set_option maxHeartbeats 800000
private def relCX {F G T : Jᵒᵖ ⥤ Cx} (u : Cx.NatX F T) (v : Cx.NatX G T)
    (x : (W.coh F).H i) (z : (W.coh G).H i) : Prop :=
  (W.cohNat u).H i x = (W.cohNat v).H i z

private def relCoef {S T : Sites J} {F : Coeffs S} {G A : Coeffs T}
    (u : F.Arrow A) (v : G.Hom A) (x : F.hcell W i) (z : G.hcell W i) : Prop :=
  u.hcell W i x = v.hcell W i z

private def deRhamCell (U : J ⥤ DiffSpace) (x : (W.coh (DiffSpace.derived.eval U)).H i) :
    (DiffSpace.deRham.coeffs U).hcell W i := x

private lemma relDR {U V : J ⥤ DiffSpace} (α : V ⟶ U) (s : DiffSpace.Scalars V ℂ)
    (x : (W.coh (DiffSpace.derived.eval U)).H i)
    (z : (W.coh (DiffSpace.Scalars.source V ℂ)).H i) :
    relCoef W i (DiffSpace.deRham.nat α) s.over.constMap.single (deRhamCell W i U x) z →
      relCX W i (DiffSpace.derived.nat α) s.augment x z := fun h => h

private lemma relTheory {I : Type*} [Category* I] {U V : I ⥤ DiffSpace}
    (j : J ⥤ I) (α : V ⟶ U) (s : DiffSpace.Scalars V ℂ) :
    relCX W i (DiffSpace.derived.nat (Functor.whiskerLeft j α)) (s.reindex j).augment =
    relCX W i ((DiffSpace.derived.nat α).whisker j.op) (s.augment.whisker j.op) := rfl

private lemma bridge (x : hcell (alg Y) W i) (z : W.HSh (an κ Y) ℂ i)
    (h : compare κ Y W i x = betti κ Y W i z) :
    (W.cohNat ((NtoHol κ).whisker Y.op)).H i x =
      (W.cohNat ((toHol κ).whisker Y.op)).H i z := by
  have hc : relCoef W i (arrow κ Y).cx (c κ Y).single
      (hcoeff (alg Y) (LogSch.spScalars K) W i x) z :=
    h.trans (DFunLike.congr_fun (Coeffs.Hom.hcell_arrow (c κ Y).single W i) z)
  have he := relDR W i (Functor.whiskerLeft Y (compareSpaces κ)) ((holScalars κ).reindex Y) x z hc
  have hh := relTheory W i Y (compareSpaces κ) (holScalars κ)
  exact Eq.mp (congrFun (congrFun hh x) z) he

end
