import Q484.Readout.SectionRadius

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology Classical
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.TangentBase

set_option maxHeartbeats 2200000

private theorem flowSecond {n : ℕ} {f g : (Fin n → ℂ) → ℂ} (u v : Fin n → ℂ)
    {b : Fin n → ℂ} (ha : AnalyticAt ℂ f b) (hg : g =ᶠ[𝓝 b] fun z => fderiv ℂ f z u) :
    fderiv ℂ g b v = fderiv ℂ (fderiv ℂ f) b v u := by
  rw [hg.fderiv_eq, fderiv_clm_apply ha.fderiv.differentiableAt (differentiableAt_const u)]
  simp

private theorem flowPerm {n : ℕ} {R : Type} (D : Fin n → R → R)
    (P : R → R → Prop) (hp : Equivalence P)
    (hc : ∀ i s t, P s t → P (D i s) (D i t))
    (hs : ∀ i j s, P (D i (D j s)) (D j (D i s)))
    {m l : ℕ} (w : Fin m → Fin n) (w' : Fin l → Fin n)
    (hw : (List.ofFn w).Perm (List.ofFn w')) (s : R) :
    P (wordDeriv D w s) (wordDeriv D w' s) := by
  let F := fun (a : List (Fin n)) (s : R) => a.foldl (fun t i => D i t) s
  have eq (k : ℕ) (u : Fin k → Fin n) (t : R) : wordDeriv D u t = F (List.ofFn u) t := by
    induction k generalizing t with
    | zero => simp [wordDeriv,F]
    | succ k ih =>
      rw [wordDeriv, List.ofFn_succ, ih]
      rfl
  have congr (a : List (Fin n)) (t r : R) (h : P t r) : P (F a t) (F a r) := by
    induction a generalizing t r with
    | nil => exact h
    | cons i a ih => exact ih _ _ (hc i _ _ h)
  have perm (a b : List (Fin n)) (h : a.Perm b) (t : R) : P (F a t) (F b t) := by
    induction h generalizing t with
    | nil => exact hp.refl _
    | cons i _ ih => exact ih (D i t)
    | swap i j a => exact congr a _ _ (hs i j t)
    | trans _ _ ih ih' => exact hp.trans (ih t) (ih' t)
  rw [eq, eq]
  exact perm _ _ hw s

variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+
      fieldRows E.total ℂ} (h : complexExponential E exp)
    {n : ℕ} (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ]
      (Fin n → ℂ))
    (D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U))
    (hD : ∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
      ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
        sectionValue C.U (D i s) y.toMul.left hy)

include h hD in
private theorem sectionFlowDerivative (y : fieldRows E.total ℂ)
    (hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U) (s : Γ(E.total.left,C.U)) (i : Fin n) :
    (fun z => sectionAt C (D i s) (y + exp (t.symm z))) =ᶠ[𝓝 0]
      fun z => fderiv ℂ (fun w => sectionAt C s (y + exp (t.symm w))) z (Pi.single i 1) := by
  obtain ⟨_,_,he,_⟩ := translatedSection C y hy s h t
  filter_upwards [he] with z hz
  obtain ⟨hm,_⟩ := hz
  let b := y + exp (t.symm z)
  obtain ⟨f,hf,he',hd⟩ := translatedSection C b hm s h t
  have hd' : HasFDerivAt (fun w => sectionAt C s (y + exp (t.symm w))) (fderiv ℂ f 0) z := by
    have hu : HasFDerivAt (fun w => w - z) (ContinuousLinearMap.id ℂ _) z :=
      (hasFDerivAt_id _).sub_const z
    have h0 : HasFDerivAt f (fderiv ℂ f 0) (z - z) := by simpa using hf.differentiableAt.hasFDerivAt
    have hh := h0.comp (f := fun w => w - z) z hu
    refine hh.congr_of_eventuallyEq ?_
    have ht : Tendsto (fun w => w - z) (𝓝 z) (𝓝 0) := by simpa using hu.continuousAt.tendsto
    filter_upwards [ht.eventually he'] with w hw
    obtain ⟨hm',heq⟩ := hw
    have hy' : y + exp (t.symm w) = b + exp (t.symm (w - z)) := by
      dsimp [b]
      rw [add_assoc, ← map_add, ← map_add, add_sub_cancel]
    simp only [Function.comp_apply, hy', sectionAt, dif_pos hm', heq]
  rw [hd'.fderiv, hd, hD b hm s i]
  exact dif_pos hm




private theorem flowGerm {d : ℕ} {R : Type} (G : R → (Fin d → ℂ) → ℂ)
    (U : Fin d → R → R) (ha : ∀ s, AnalyticAt ℂ (G s) 0)
    (hd : ∀ s i, G (U i s) =ᶠ[𝓝 0] fun z => fderiv ℂ (G s) z (Pi.single i 1))
    {m l : ℕ} (w : Fin m → Fin d) (w' : Fin l → Fin d)
    (hw : (List.ofFn w).Perm (List.ofFn w')) (s : R) :
    G (wordDeriv U w s) 0 = G (wordDeriv U w' s) 0 := by
  apply EventuallyEq.eq_of_nhds
  refine flowPerm U (fun a b => G a =ᶠ[𝓝 0] G b)
    ⟨fun _ => EventuallyEq.rfl, fun h => h.symm, fun h h' => h.trans h'⟩
    ?_ ?_ w w' hw s
  · intro i a b hab
    refine (hd a i).trans (EventuallyEq.trans ?_ (hd b i).symm)
    filter_upwards [hab.fderiv (𝕜 := ℂ)] with z hz
    exact congrArg (fun l : (Fin d → ℂ) →L[ℂ] ℂ => l (Pi.single i 1)) hz
  · intro i j a
    refine (hd (U j a) i).trans (EventuallyEq.trans ?_ (hd (U i a) j).symm)
    filter_upwards [(ha a).eventually_analyticAt, eventually_eventually_nhds.mpr (hd a i),
      eventually_eventually_nhds.mpr (hd a j)] with z hz hi hj
    exact (flowSecond _ _ hz hj).trans
      ((hz.contDiffAt.isSymmSndFDerivAt_of_omega.eq _ _).trans (flowSecond _ _ hz hi).symm)

include h hD in
theorem flowCommute (σ : L →ₐ[K] ℂ) (x : fieldRows E.total L)
    (hx : x.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U) (s : Γ(E.total.left,C.U))
    {m l : ℕ} (w : Fin m → Fin n) (w' : Fin l → Fin n)
    (hw : (List.ofFn w).Perm (List.ofFn w')) :
    sectionValue C.U (wordDeriv D w s) x.toMul.left hx =
      sectionValue C.U (wordDeriv D w' s) x.toMul.left hx := by
  let y := restrictPoints E.total (embeddingArrow σ) x
  have hy := chartOrbit_mem C σ x hx
  have he := flowGerm (fun a z => sectionAt C a (y + exp (t.symm z))) D
    (sectionAt_analytic C h t y hy) (sectionFlowDerivative C h t D hD y hy) w w' hw s
  have he' (a : Γ(E.total.left,C.U)) :
      sectionAt C a y = σ (sectionValue C.U a x.toMul.left hx) := by
    rw [sectionAt, dif_pos hy]
    exact sectionValue_embedding σ.toRingHom C.U a x.toMul.left hx
  apply σ.injective
  simpa only [map_zero, add_zero, he'] using! he

end Q484.Readout


