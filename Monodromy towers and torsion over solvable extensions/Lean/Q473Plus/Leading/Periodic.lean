import Q473Plus.Leading.Index
import Q473Plus.Exact.LeadingAction
import Q473Plus.PrescribedWords

namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Exact Exact.Words

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem leading_fields_from_blocks (analytic : Q473.ModelBridge.GeometricUniformisation) {w : ℕ → ℕ} {q r u : ℕ}
    (bits : ∀ i, w i ≤ 1) (period : ∀ i, w (i + q) = w i) (hq : 0 < q)
    (cop : Nat.Coprime u n) (hu : 0 < u) (hun : u < n) (hr : r % n = u)
    (frac : block w 0 q * n = (2 ^ q - 1) * u) (large : n ≤ r)
    (first last middle : Fin n) (hf : first.val = 0) (hl : last.val = n - 1)
    (hm : middle.val = (n+1)/2-1)
    (distinct : middle ≠ last) (quotients : HasFiniteQuotients)
    (A : AbelianVariety K) (dim : A.dim = n)
    (E : LayerCoordinates p (Fin (2*n)) A.Points)
    (g : (Fin (2*n) → ℤ_[p]) ≃+ ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (triv : ∀ σ : Gal K, ∀ x : killedBy A.Points p 1, σ • x.val = x.val)
    (away : ∀ l : ℕ, l.Prime → l ≠ p → ∀ x : SolTorsion A, l • x = 0 → x = 0)
    {T : Type*} [TopologicalSpace T] (ρ : Gal K → T)
    (D : T → ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) → ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (cont : ∀ x, Continuous fun t => D t x)
    (act : ∀ σ x, g ((LayerCoordinates.representation (Gal K) E σ).val.transpose.mulVec x) = D (ρ σ) (g x))
    (inside : ∀ h, ∀ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h),
      ∃ a ∈ closure (ρ '' (Subgroup.derivedSeries (Gal K) h : Set (Gal K))),
        ∀ x, ∃ e, D a x - x - blockLie Z x = p^((r*2^h)/n+3) • e)
    (outside : ∀ h, ∀ σ ∈ Subgroup.derivedSeries (Gal K) h,
      ∃ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h),
        ∀ x, ∃ e, D (ρ σ) x - x - blockLie Z x = p^((r*2^h)/n+3) • e) :
    ∃ (B : AbelianVariety K) (f : GroundMap A B),
      B.dim = n ∧ Finite f.pts.ker ∧ (∃ a ≤ 2*n, Nat.card f.pts.ker = p^a) ∧
      Function.Surjective f.pts ∧ (∃ t : GroundMap B A, ∀ y, f.pts (t.pts y) = p • y) ∧
      ∀ h, Nat.card (B.fieldTorsion (solvableLayer K h)) = p ^ (2*r*2^h - (2*n-2) + w h) ∧
        Nat.card (A.fieldTorsion (solvableLayer K h)) = p ^ (2*r*2^h) := by
  obtain ⟨odd,hn⟩ := denominator hq hu hun cop frac
  have rem (h : ℕ) := (orbit bits period hq odd hu hun hr frac h).1
  obtain ⟨B,f,t,F,d,fin,card,sur,tf,ft,other,range⟩ :=
    plane_lattice_isogeny analytic quotients A dim first last middle distinct E g triv away
  have top : g.toAddMonoidHom.range = ⊤ := AddMonoidHom.range_eq_top.mpr g.surjective
  refine ⟨B,f,d,fin,card,sur,⟨t,ft⟩,word_fields_from_lattices analytic bits period hq cop hu hun hr frac
    large first last middle hf hl hm B A other away F E _ _ range top
    (fun h => weightSL (p : ℤ_[p]) n (r*2^h)) (fun _ => rfl) ?_ ?_⟩
  · intro h x
    rw [← leading_block_index F (g.toAddMonoidHom.comp (tatePull E F f.pts)) ρ D cont
      (by intro σ v; simp only [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
        dual_natural E F f.pts σ (f.equivariant σ),act]) h _ range _ hn (rem h) (plane_contains_p first last middle) (outside h) (inside h)]
    exact quotient_difference_criterion E F f.pts t.pts ft f.equivariant g (fun σ => D (ρ σ)) act _ range h x
  · intro h x
    rw [← leading_block_index E g.toAddMonoidHom ρ D cont act h _ top _ hn (rem h) (fun _ => AddSubgroup.mem_top _) (outside h) (inside h),← top]
    exact difference_criterion E g.toAddMonoidHom g.injective (fun σ => D (ρ σ)) act h x

end Q473Plus




namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Exact Exact.Words

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem leading_fields_congruence (analytic : Q473.ModelBridge.GeometricUniformisation) {w : ℕ → ℕ} {q r u : ℕ}
    (bits : ∀ i, w i ≤ 1) (period : ∀ i, w (i + q) = w i) (hq : 0 < q)
    (cop : Nat.Coprime u n) (hu : 0 < u) (hun : u < n) (hr : r % n = u)
    (frac : block w 0 q * n = (2 ^ q - 1) * u) (large : 2*n ≤ r)
    (first last middle : Fin n) (hf : first.val = 0) (hl : last.val = n - 1)
    (hm : middle.val = (n+1)/2-1)
    (distinct : middle ≠ last) (quotients : HasFiniteQuotients)
    (A : AbelianVariety K) (dim : A.dim = n)
    (E : LayerCoordinates p (Fin (2*n)) A.Points)
    (g : (Fin (2*n) → ℤ_[p]) ≃+ ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (away : ∀ l : ℕ, l.Prime → l ≠ p → ∀ x : SolTorsion A, l • x = 0 → x = 0)
    {T : Type*} [TopologicalSpace T] (ρ : Gal K → T)
    (D : T → ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) → ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (cont : ∀ x, Continuous fun t => D t x)
    (act : ∀ σ x, g ((LayerCoordinates.representation (Gal K) E σ).val.transpose.mulVec x) = D (ρ σ) (g x))

    (inside : ∀ h, ∀ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h),
      ∃ a ∈ closure (ρ '' (Subgroup.derivedSeries (Gal K) h : Set (Gal K))),
        ∀ x, ∃ e, D a x - x - blockLie Z x = p^((r*2^h)/n+3) • e)
    (outside : ∀ h, ∀ σ ∈ Subgroup.derivedSeries (Gal K) h,
      ∃ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h),
        ∀ x, ∃ e, D (ρ σ) x - x - blockLie Z x = p^((r*2^h)/n+3) • e) :
    ∃ (B : AbelianVariety K) (f : GroundMap A B),
      B.dim = n ∧ Finite f.pts.ker ∧ (∃ a ≤ 2*n, Nat.card f.pts.ker = p^a) ∧
      Function.Surjective f.pts ∧ (∃ t : GroundMap B A, ∀ y, f.pts (t.pts y) = p • y) ∧
      ∀ h, Nat.card (B.fieldTorsion (solvableLayer K h)) = p ^ (2*r*2^h - (2*n-2) + w h) ∧
        Nat.card (A.fieldTorsion (solvableLayer K h)) = p ^ (2*r*2^h) := by
  refine leading_fields_from_blocks analytic bits period hq cop hu hun hr frac (by omega) first last middle
    hf hl hm distinct quotients A dim E g ?_ away ρ D cont act inside outside
  intro σ
  apply trivial_first_layer E g σ
  intro x
  rw [act]
  obtain ⟨Z,hZ,he⟩ := outside 0 σ (by simp)
  have ht : 2*n ≤ r*2^0 := by simpa using large
  obtain ⟨y,hy⟩ := he (g x)
  have a : ∃ z, blockLie Z (g x) = p • z := by
    obtain ⟨B,hB⟩ := weight_deep ht hZ
    refine ⟨p • blockLie B (g x),?_⟩
    rw [hB,pow_two,mul_smul,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]
    simp only [blockLie,Matrix.transpose_smul,Matrix.smul_mulVec,Prod.smul_mk,smul_neg]
  obtain ⟨z,hz⟩ := a
  refine ⟨p^((r*2^0)/n+2) • y + z,?_⟩
  rw [← sub_add_cancel (D (ρ σ) (g x) - g x) (blockLie Z (g x)),hy,hz,
    smul_add,← mul_smul,← pow_succ']
end Q473Plus


namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Exact Exact.Words

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem leading_fields_image (analytic : Q473.ModelBridge.GeometricUniformisation) {w : ℕ → ℕ} {q r u : ℕ}
    (bits : ∀ i, w i ≤ 1) (period : ∀ i, w (i + q) = w i) (hq : 0 < q)
    (cop : Nat.Coprime u n) (hu : 0 < u) (hun : u < n) (hr : r % n = u)
    (frac : block w 0 q * n = (2 ^ q - 1) * u) (large : 2*n ≤ r)
    (first last middle : Fin n) (hf : first.val = 0) (hl : last.val = n - 1)
    (hm : middle.val = (n+1)/2-1)
    (distinct : middle ≠ last) (quotients : HasFiniteQuotients)
    (A : AbelianVariety K) (dim : A.dim = n)
    (E : LayerCoordinates p (Fin (2*n)) A.Points)
    (g : (Fin (2*n) → ℤ_[p]) ≃+ ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (away : ∀ l : ℕ, l.Prime → l ≠ p → ∀ x : SolTorsion A, l • x = 0 → x = 0)
    {T : Type*} [TopologicalSpace T] (U : Subgroup (Matrix.GeneralLinearGroup (Fin (2*n)) ℤ_[p])) (image : (LayerCoordinates.representation (Gal K) E).range = U) (π : Matrix.GeneralLinearGroup (Fin (2*n)) ℤ_[p] → T)
    (D : T → ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) → ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (cont : ∀ x, Continuous fun t => D t x)
    (act : ∀ M x, g (Matrix.mulVec (Matrix.transpose (M : Matrix.GeneralLinearGroup (Fin (2*n)) ℤ_[p]).val) x) = D (π M) (g x))

    (inside : ∀ h, ∀ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h),
      ∃ a ∈ closure ((fun u : U => π u.val) '' (Subgroup.derivedSeries U h : Set U)),
        ∀ x, ∃ e, D a x - x - blockLie Z x = p^((r*2^h)/n+3) • e)
    (outside : ∀ h, ∀ σ ∈ Subgroup.derivedSeries U h,
      ∃ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h),
        ∀ x, ∃ e, D (π σ.val) x - x - blockLie Z x = p^((r*2^h)/n+3) • e) :
    ∃ (B : AbelianVariety K) (f : GroundMap A B),
      B.dim = n ∧ Finite f.pts.ker ∧ (∃ a ≤ 2*n, Nat.card f.pts.ker = p^a) ∧
      Function.Surjective f.pts ∧ (∃ t : GroundMap B A, ∀ y, f.pts (t.pts y) = p • y) ∧
      ∀ h, Nat.card (B.fieldTorsion (solvableLayer K h)) = p ^ (2*r*2^h - (2*n-2) + w h) ∧
        Nat.card (A.fieldTorsion (solvableLayer K h)) = p ^ (2*r*2^h) := by
  let ρ := LayerCoordinates.representation (Gal K) E
  refine leading_fields_congruence analytic bits period hq cop hu hun hr frac large first last middle
    hf hl hm distinct quotients A dim E g away (fun σ => π (ρ σ)) D cont (fun σ => act (ρ σ))
    ?_ ?_
  · intro h Z hZ
    rw [derived_range_project ρ U image h π]
    exact inside h Z hZ
  · intro h σ hσ
    have mem : ρ σ ∈ U.subtype '' (Subgroup.derivedSeries U h : Set U) := by
      rw [← derived_range_image ρ U image h]
      exact ⟨σ,hσ,rfl⟩
    obtain ⟨u,hu,eq⟩ := mem
    rw [← eq]
    exact outside h u hu
end Q473Plus




namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Exact Exact.Words

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem leading_fields_adelic (analytic : Q473.ModelBridge.GeometricUniformisation) {w : ℕ → ℕ} {q r u : ℕ}
    (bits : ∀ i, w i ≤ 1) (period : ∀ i, w (i + q) = w i) (hq : 0 < q)
    (cop : Nat.Coprime u n) (hu : 0 < u) (hun : u < n) (hr : r % n = u)
    (frac : block w 0 q * n = (2 ^ q - 1) * u) (large : 2*n ≤ r)
    (first last middle : Fin n) (hf : first.val = 0) (hl : last.val = n - 1)
    (hm : middle.val = (n+1)/2-1)
    (distinct : middle ≠ last) (quotients : HasFiniteQuotients)
    (A : AbelianVariety K) (dim : A.dim = n)
    (C : LayerCoordinates p (Fin (2*n)) A.Points)
    {F : ℕ → Type*} [∀ i, Group (F i)] [∀ i, TopologicalSpace (F i)]
    (ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* ∀ i, F i)
    (contρ : Continuous ρ) (sur : Function.Surjective ρ)
    (j : F p →* Matrix.GeneralLinearGroup (Fin (2*n)) ℤ_[p])
    (compat : j.comp ((Pi.evalMonoidHom F p).comp ρ) = LayerCoordinates.representation (Gal K) C)
    (res : ∀ (l : ℕ) [Fact l.Prime], l ≠ p → wordResidual n A l ρ)
    (V : Subgroup (F p)) (op : IsOpen (V : Set (F p)))
    (g : (Fin (2*n) → ℤ_[p]) ≃+ ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    {T : Type*} [TopologicalSpace T] (π : Matrix.GeneralLinearGroup (Fin (2*n)) ℤ_[p] → T)
    (D : T → ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) → ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (cont : ∀ x, Continuous fun t => D t x)
    (act : ∀ M x, g (Matrix.mulVec (Matrix.transpose (M : Matrix.GeneralLinearGroup (Fin (2*n)) ℤ_[p]).val) x) = D (π M) (g x))

    (inside : ∀ h, ∀ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h),
      ∃ a ∈ closure ((fun u : V.map j => π u.val) '' (Subgroup.derivedSeries (V.map j) h : Set ↥(V.map j))),
        ∀ x, ∃ e, D a x - x - blockLie Z x = p^((r*2^h)/n+3) • e)
    (outside : ∀ h, ∀ σ ∈ Subgroup.derivedSeries (V.map j) h,
      ∃ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h),
        ∀ x, ∃ e, D (π σ.val) x - x - blockLie Z x = p^((r*2^h)/n+3) • e) :
    ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
      ∀ [NumberField ↥E], ∃ (P : PullbackModel A (baseSpecMap E))
        (B : AbelianVariety ↥E) (f : GroundMap P.variety B),
      P.variety.dim = n ∧ B.dim = n ∧ Finite f.pts.ker ∧ (∃ a ≤ 2*n, Nat.card f.pts.ker = p^a) ∧
      Function.Surjective f.pts ∧ (∃ t : GroundMap B P.variety, ∀ y, f.pts (t.pts y) = p • y) ∧
      ∀ h, Nat.card (B.fieldTorsion (solvableLayer ↥E h)) = p ^ (2*r*2^h - (2*n-2) + w h) ∧
        Nat.card (P.variety.fieldTorsion (solvableLayer ↥E h)) = p ^ (2*r*2^h) := by
  obtain ⟨_,hn⟩ := denominator hq hu hun cop frac
  obtain ⟨E,fin,base⟩ := word_base_change hn A C ρ contρ sur j compat res V op
  refine ⟨E,fin,?_⟩
  intro inst
  letI : FiniteDimensional K E := fin
  obtain ⟨P,hd⟩ := word_dimension A E
  obtain ⟨⟨L,im⟩,away⟩ := base P
  obtain ⟨B,f,result⟩ := leading_fields_image analytic bits period hq cop hu hun hr frac large first last middle
    hf hl hm distinct quotients P.variety (hd.trans dim) L g away (V.map j) im π D cont act inside outside
  exact ⟨P,B,f,hd.trans dim,result⟩
end Q473Plus






namespace Q473Plus
open Q473.Division Q473.ModelBridge Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Exact Exact.Words

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem leading_fields_simple (analytic : Q473.ModelBridge.GeometricUniformisation) {w : ℕ → ℕ} {q r u : ℕ}
    (bits : ∀ i, w i ≤ 1) (period : ∀ i, w (i + q) = w i) (hq : 0 < q)
    (cop : Nat.Coprime u n) (hu : 0 < u) (hun : u < n) (hr : r % n = u)
    (frac : block w 0 q * n = (2 ^ q - 1) * u) (large : 2*n ≤ r)


    (quotients : HasFiniteQuotients)
    (A : AbelianVariety K) (dim : A.dim = n) (poincare : PoincareDecomposition) (ends : ↥(geometricEndRing A) ≃+* ℤ)
    (C : LayerCoordinates p (Fin (2*n)) A.Points)
    {F : ℕ → Type*} [∀ i, Group (F i)] [∀ i, TopologicalSpace (F i)]
    (ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* ∀ i, F i)
    (contρ : Continuous ρ) (sur : Function.Surjective ρ)
    (j : F p →* Matrix.GeneralLinearGroup (Fin (2*n)) ℤ_[p])
    (compat : j.comp ((Pi.evalMonoidHom F p).comp ρ) = LayerCoordinates.representation (Gal K) C)
    (res : ∀ (l : ℕ) [Fact l.Prime], l ≠ p → wordResidual n A l ρ)
    (V : Subgroup (F p)) (op : IsOpen (V : Set (F p)))
    (g : (Fin (2*n) → ℤ_[p]) ≃+ ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    {T : Type*} [TopologicalSpace T] (π : Matrix.GeneralLinearGroup (Fin (2*n)) ℤ_[p] → T)
    (D : T → ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) → ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (cont : ∀ x, Continuous fun t => D t x)
    (act : ∀ M x, g (Matrix.mulVec (Matrix.transpose (M : Matrix.GeneralLinearGroup (Fin (2*n)) ℤ_[p]).val) x) = D (π M) (g x))

    (inside : ∀ h, ∀ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h),
      ∃ a ∈ closure ((fun u : V.map j => π u.val) '' (Subgroup.derivedSeries (V.map j) h : Set ↥(V.map j))),
        ∀ x, ∃ e, D a x - x - blockLie Z x = p^((r*2^h)/n+3) • e)
    (outside : ∀ h, ∀ σ ∈ Subgroup.derivedSeries (V.map j) h,
      ∃ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h),
        ∀ x, ∃ e, D (π σ.val) x - x - blockLie Z x = p^((r*2^h)/n+3) • e) :
    ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
      ∀ [NumberField ↥E], ∃ (P : PullbackModel A (baseSpecMap E))
        (B : AbelianVariety ↥E) (f : GroundMap P.variety B),
      P.variety.dim = n ∧ B.dim = n ∧ Nonempty (↥(geometricEndRing B) ≃+* ℤ) ∧ (∃ Q : PullbackModel B (geometricSpec ↥E).hom, SimpleOverClosure Q.variety) ∧ Finite f.pts.ker ∧ (∃ a ≤ 2*n, Nat.card f.pts.ker = p^a) ∧
      Function.Surjective f.pts ∧ (∃ t : GroundMap B P.variety, ∀ y, f.pts (t.pts y) = p • y) ∧
      ∀ h, Nat.card (B.fieldTorsion (solvableLayer ↥E h)) = p ^ (2*r*2^h - (2*n-2) + w h) ∧
        Nat.card (P.variety.fieldTorsion (solvableLayer ↥E h)) = p ^ (2*r*2^h) := by
  obtain ⟨_,hn⟩ := denominator hq hu hun cop frac
  let first : Fin n := ⟨0,by omega⟩
  let last : Fin n := ⟨n-1,by omega⟩
  let middle : Fin n := ⟨(n+1)/2-1,by omega⟩
  have distinct : middle ≠ last := by
    intro h
    have := congrArg Fin.val h
    simp only [middle,last] at this
    omega
  obtain ⟨E,fin,realize⟩ := leading_fields_adelic analytic bits period hq cop hu hun hr frac large
    first last middle rfl rfl rfl distinct quotients A dim C ρ contρ sur j compat res V op g π D cont
    act inside outside
  refine ⟨E,fin,?_⟩
  intro inst
  obtain ⟨P,B,f,dP,dB,ff,card,surj,⟨t,ht⟩,counts⟩ := realize
  have pos : 0 < B.dim := by omega
  obtain ⟨e⟩ := scalar_change_quotient analytic A ends E P B pos f t p (Fact.out : p.Prime).pos surj ht
  obtain ⟨Q,_,simple⟩ := scalar_geometric_simple analytic poincare B pos e
  exact ⟨P,B,f,dP,dB,⟨e⟩,⟨Q,simple⟩,ff,card,surj,⟨t,ht⟩,counts⟩
end Q473Plus



namespace Q473Plus
open Q473.Division Q473.ModelBridge Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Exact Exact.Words

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem leading_fields_full_image (analytic : Q473.ModelBridge.GeometricUniformisation) {w : ℕ → ℕ} {q r u : ℕ}
    (bits : ∀ i, w i ≤ 1) (period : ∀ i, w (i + q) = w i) (hq : 0 < q)
    (cop : Nat.Coprime u n) (hu : 0 < u) (hun : u < n) (hr : r % n = u)
    (frac : block w 0 q * n = (2 ^ q - 1) * u) (large : 2*n ≤ r)


    (quotients : HasFiniteQuotients)
    (A : AbelianVariety K) (dim : A.dim = n) (poincare : PoincareDecomposition)
    (C : LayerCoordinates p (Fin (2*n)) A.Points)
    {F : ℕ → Type*} [∀ i, Group (F i)] [∀ i, TopologicalSpace (F i)]
    (ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* ∀ i, F i)
    (contρ : Continuous ρ) (sur : Function.Surjective ρ)
    (j : F p →* Matrix.GeneralLinearGroup (Fin (2*n)) ℤ_[p])
    (compat : j.comp ((Pi.evalMonoidHom F p).comp ρ) = LayerCoordinates.representation (Gal K) C)
    (Bform : (Fin (2*n) → ℤ_[p]) →ₗ[ℤ_[p]] (Fin (2*n) → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p])
    (alt : ∀ x, Bform x x = 0) (a b : Fin (2*n) → ℤ_[p]) (hab : Bform a b = 1)
    (full : ∀ e : (Fin (2*n) → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin (2*n) → ℤ_[p]),
      (∀ x y, Bform (e x) (e y) = Bform x y) → ∃ z, ∀ x, (j z).val.mulVec x = e x)
    (res : ∀ (l : ℕ) [Fact l.Prime], l ≠ p → wordResidual n A l ρ)
    (V : Subgroup (F p)) (op : IsOpen (V : Set (F p)))
    (g : (Fin (2*n) → ℤ_[p]) ≃+ ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    {T : Type*} [TopologicalSpace T] (π : Matrix.GeneralLinearGroup (Fin (2*n)) ℤ_[p] → T)
    (D : T → ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) → ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (cont : ∀ x, Continuous fun t => D t x)
    (act : ∀ M x, g (Matrix.mulVec (Matrix.transpose (M : Matrix.GeneralLinearGroup (Fin (2*n)) ℤ_[p]).val) x) = D (π M) (g x))

    (inside : ∀ h, ∀ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h),
      ∃ a ∈ closure ((fun u : V.map j => π u.val) '' (Subgroup.derivedSeries (V.map j) h : Set ↥(V.map j))),
        ∀ x, ∃ e, D a x - x - blockLie Z x = p^((r*2^h)/n+3) • e)
    (outside : ∀ h, ∀ σ ∈ Subgroup.derivedSeries (V.map j) h,
      ∃ Z ∈ weightSL (p : ℤ_[p]) n (r*2^h),
        ∀ x, ∃ e, D (π σ.val) x - x - blockLie Z x = p^((r*2^h)/n+3) • e) :
    ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
      ∀ [NumberField ↥E], ∃ (P : PullbackModel A (baseSpecMap E))
        (B : AbelianVariety ↥E) (f : GroundMap P.variety B),
      P.variety.dim = n ∧ B.dim = n ∧ Nonempty (↥(geometricEndRing B) ≃+* ℤ) ∧ (∃ Q : PullbackModel B (geometricSpec ↥E).hom, SimpleOverClosure Q.variety) ∧ Finite f.pts.ker ∧ (∃ a ≤ 2*n, Nat.card f.pts.ker = p^a) ∧
      Function.Surjective f.pts ∧ (∃ t : GroundMap B P.variety, ∀ y, f.pts (t.pts y) = p • y) ∧
      ∀ h, Nat.card (B.fieldTorsion (solvableLayer ↥E h)) = p ^ (2*r*2^h - (2*n-2) + w h) ∧
        Nat.card (P.variety.fieldTorsion (solvableLayer ↥E h)) = p ^ (2*r*2^h) := by
  obtain ⟨ends⟩ := Elliptic.integer_ends_of_full analytic A (by omega) C Bform alt a b hab
    ρ sur j compat full
  exact leading_fields_simple analytic bits period hq cop hu hun hr frac large quotients
    A dim poincare ends C ρ contρ sur j compat res V op g π D cont act inside outside

end Q473Plus





namespace Q473Plus
open Surface
open Q473.Division Q473.ModelBridge Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Exact Exact.Words

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem leading_fields_symplectic (analytic : Q473.ModelBridge.GeometricUniformisation) {w : ℕ → ℕ} {q r u : ℕ}
    (bits : ∀ i, w i ≤ 1) (period : ∀ i, w (i + q) = w i) (hq : 0 < q)
    (cop : Nat.Coprime u n) (hu : 0 < u) (hun : u < n) (hr : r % n = u)
    (frac : block w 0 q * n = (2 ^ q - 1) * u) (large : 30*n ≤ r)


    (quotients : HasFiniteQuotients)
    (A : AbelianVariety K) (dim : A.dim = n) (poincare : PoincareDecomposition)
    {F : ℕ → Type*} [∀ i, Group (F i)] [∀ i, TopologicalSpace (F i)]
    (ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* ∀ i, F i)
    (contρ : Continuous ρ) (sur : Function.Surjective ρ)
    (places : ∀ (l : ℕ) [Fact l.Prime], ∃ (C : LayerCoordinates l (Fin (2*n)) A.Points)
      (b : F l →* blockGSp ℤ_[l] n), Function.Surjective b ∧ Continuous b ∧
        ((wordEmbed ℤ_[l] n).comp b).comp ((Pi.evalMonoidHom F l).comp ρ) =
          LayerCoordinates.representation (Gal K) C)
    :
    ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
      ∀ [NumberField ↥E], ∃ (P : PullbackModel A (baseSpecMap E))
        (B : AbelianVariety ↥E) (f : GroundMap P.variety B),
      P.variety.dim = n ∧ B.dim = n ∧ Nonempty (↥(geometricEndRing B) ≃+* ℤ) ∧ (∃ Q : PullbackModel B (geometricSpec ↥E).hom, SimpleOverClosure Q.variety) ∧ Finite f.pts.ker ∧ (∃ a ≤ 2*n, Nat.card f.pts.ker = p^a) ∧
      Function.Surjective f.pts ∧ (∃ t : GroundMap B P.variety, ∀ y, f.pts (t.pts y) = p • y) ∧
      ∀ h, Nat.card (B.fieldTorsion (solvableLayer ↥E h)) = p ^ (2*r*2^h - (2*n-2) + w h) ∧
        Nat.card (P.variety.fieldTorsion (solvableLayer ↥E h)) = p ^ (2*r*2^h) := by
  obtain ⟨odd,hn⟩ := denominator hq hu hun cop frac
  have cr : Nat.Coprime r n := by
    change Nat.gcd r n = 1
    rw [Nat.gcd_comm,Nat.gcd_rec n r,hr]
    exact cop
  obtain ⟨C,b,s,c,compat⟩ := places p
  obtain ⟨U,op,layers⟩ := leading_symplectic p hn odd cr large
  obtain ⟨V,ov,images⟩ := word_open_range b s c U op
  obtain ⟨a,d,ha⟩ := blockForm_pair ℤ_[p] n (by omega)
  refine leading_fields_full_image analytic bits period hq cop hu hun hr frac (by omega)
    quotients A dim poincare C ρ contρ sur ((wordEmbed ℤ_[p] n).comp b) compat
    (blockForm ℤ_[p] n) (blockForm_alt ℤ_[p] n) a d ha ?_ ?_ V ov
    ((blockVector ℤ_[p] n).toAddEquiv.trans (wordPair ℤ_[p] n))
    (wordProject ℤ_[p] n) (wordAction ℤ_[p] n) (wordAction_continuous ℤ_[p] n)
    (wordAction_compat ℤ_[p] n) ?_ ?_
  · intro e he
    obtain ⟨z,hz⟩ := blockForm_full ℤ_[p] n e he
    obtain ⟨y,rfl⟩ := s z
    exact ⟨y,hz⟩
  · intro l hl _
    obtain ⟨D,b',sb,_,eq⟩ := places l
    exact Elliptic.wordResidual_blocks A ρ D b' sb eq
  · intro h Z hz
    rw [images h]
    obtain ⟨y,⟨u,hu,rfl⟩,hy⟩ := (layers h).2 Z hz
    exact ⟨_,subset_closure ⟨u,hu,rfl⟩,leading_action (by omega) hy⟩
  · intro h x hx
    have mem := Set.mem_image_of_mem (fun u : V.map ((wordEmbed ℤ_[p] n).comp b) =>
      wordProject ℤ_[p] n u.val) hx
    rw [images h] at mem
    obtain ⟨y,hy,ey⟩ := mem
    obtain ⟨Z,hZ,he⟩ := (layers h).1 y.val ⟨y,hy,rfl⟩
    change y.val.val.val = wordProject ℤ_[p] n x.val at ey
    rw [← ey]
    exact ⟨Z,hZ,leading_action (by omega) he⟩
end Q473Plus



namespace Q473Plus
open Surface
open Q473.Division Q473.ModelBridge Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Exact Exact.Words

theorem leading_periodic_words
    (analytic : GeometricUniformisation) (quotients : HasFiniteQuotients)
    (poincare : PoincareDecomposition) (full : FullSymplecticExistence)
    (p : ℕ) [Fact p.Prime]
    {w : ℕ → ℕ} {q : ℕ} (bits : ∀ i, w i ≤ 1)
    (period : ∀ i, w (i + q) = w i) (hq : 0 < q) (changes : ∃ i j, w i ≠ w j) :
    ∃ u n : ℕ, Nat.Coprime u n ∧ 0 < u ∧ u < n ∧
      block w 0 q * n = (2 ^ q - 1) * u ∧
      ∃ A : AbelianVariety ℚ, A.dim = n ∧ ∀ r : ℕ, 30*n ≤ r → r % n = u →
    ∃ E : IntermediateField ℚ (AlgebraicClosure ℚ), FiniteDimensional ℚ E ∧
      ∃ (_ : NumberField ↥E) (P : PullbackModel A (baseSpecMap E))
        (B : AbelianVariety ↥E) (f : GroundMap P.variety B),
      P.variety.dim = n ∧ B.dim = n ∧ Nonempty (↥(geometricEndRing B) ≃+* ℤ) ∧ (∃ Q : PullbackModel B (geometricSpec ↥E).hom, SimpleOverClosure Q.variety) ∧ Finite f.pts.ker ∧ (∃ a ≤ 2*n, Nat.card f.pts.ker = p^a) ∧
      Function.Surjective f.pts ∧ (∃ t : GroundMap B P.variety, ∀ y, f.pts (t.pts y) = p • y) ∧
      ∀ h, Nat.card (B.fieldTorsion (solvableLayer ↥E h)) = p ^ (2*r*2^h - (2*n-2) + w h) ∧
        Nat.card (P.variety.fieldTorsion (solvableLayer ↥E h)) = p ^ (2*r*2^h) := by
  obtain ⟨u,n,cop,hu,hun,frac⟩ := reduced_word bits period hq changes
  obtain ⟨_,hn⟩ := denominator hq hu hun cop frac
  obtain ⟨A,dim,F,gr,top,ρ,cont,sur,places⟩ := full n hn
  refine ⟨u,n,cop,hu,hun,frac,A,dim,?_⟩
  intro r large hr
  obtain ⟨E,fin,run⟩ := leading_fields_symplectic (p := p) analytic bits period hq cop hu hun hr frac large
    quotients A dim poincare ρ cont sur places
  letI : NumberField ↥E := NumberField.of_module_finite ℚ E
  exact ⟨E,fin,inferInstance,run⟩
end Q473Plus
