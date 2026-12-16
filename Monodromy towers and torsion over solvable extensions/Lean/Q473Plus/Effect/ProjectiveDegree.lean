import Q473Plus.Effect.ProjectiveSections
import Q473Plus.Effect.RosatiDegree

namespace Q473Plus.Effect.Coleman
open Q473.Polar Module Q473Plus.Effect.RankTables CornerTransport MulOpposite
open scoped Matrix
open Q473Plus.Effect.Atlas UniformBombieriLang.BirationalTypes UniformBombieriLang.UniformPoints.PointBounds
variable {E Γ G H Y W R V : Type*} [Ring E] [StarRing E] [NormedRing R]
    [NormedSpace ℚ R] [StarRing R] [AddCommGroup G] [AddCommGroup H] [AddCommGroup W]
    [NormedAddCommGroup V] [Module ℚ V] [Module R V] [FiniteDimensional ℚ V] {P u : ℕ}

theorem projective_geometry {A₀ k : Type} [Field k] [CharZero k] {q : ℕ}
    (c : A₀ → k) (check : PresentationCode A₀ q → Bool)
    (geometry : ∀ (L : Type) [Field L] [Algebra k L],
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (f : L →ₐ[k] Ω)
        (v : (Fin q → Ω) → Prop) (o : (Fin q → Ω) → (Fin q → Ω) → Prop)
        (B : PresentationCode A₀ q),
        (∀ A, check A = true ↔ acceptable c v o A) ∧ acceptable c v o B ∧
        ∀ (t : Fin q → Ω) (y : Fin B.1 → Ω), Joint.relation B.2.2.2 c t y →
          ProjectiveSections k (IntermediateField.adjoin k (Set.range y)))
    : ∀ (L : Type) [Field L] [Algebra k L],
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (f : L →ₐ[k] Ω)
        (v : (Fin q → Ω) → Prop) (o : (Fin q → Ω) → (Fin q → Ω) → Prop)
        (B : PresentationCode A₀ q),
        (∀ A, check A = true ↔ acceptable c v o A) ∧ acceptable c v o B ∧
        ∀ (t : Fin q → Ω) (y : Fin B.1 → Ω), Joint.relation B.2.2.2 c t y → ∀ W : IntermediateField k L,
          W.map f = IntermediateField.adjoin k (Set.range y) → GeneralType k W := by
  intro L _ _
  obtain ⟨Ω,hΩ,ha,hcl,f,v,o,B,all,valid,forms⟩ := geometry L
  exact ⟨Ω,hΩ,ha,hcl,f,v,o,B,all,valid,fun t y hy =>
    projective_coordinate_field y (forms t y hy) f⟩

theorem projective_degree [FiniteDimensional ℚ R] {m d q : ℕ}
    {A₀ k : Type} [Encodable A₀] [Field k] [CharZero k] [IsAlgClosed k]
    {Δ : Type*} [Finite Δ]
    (count : Count) (c : A₀ → k) (one : A₀) (hone : c one = 1)
    (K : IntermediateField (IntermediateField.adjoin ℚ (∅ : Set k)) k)
    [FiniteDimensional ℚ K] [IsGalois K k] (hc : ∀ r, c r ∈ K)
    (check : PresentationCode A₀ q → Bool)
    (deg : ℕ) (hdeg : deg ≤ d)
    (red : Δ → Fin (2*(4*m)) → Fin (2*(4*m)) → ZMod (level (4*m))) (hred : Function.Injective red)
    (degree : Module.finrank ℚ K ≤ deg * Nat.card Δ)
    (valid : (Fin q → k) → Prop) (orbit : (Fin q → k) → (Fin q → k) → Prop)
    (qe : ∀ A, check A = true ↔ acceptable c valid orbit A)
    (geometry : ∀ (L : Type) [Field L] [Algebra k L],
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (f : L →ₐ[k] Ω)
        (v : (Fin q → Ω) → Prop) (o : (Fin q → Ω) → (Fin q → Ω) → Prop)
        (B : PresentationCode A₀ q),
        (∀ A, check A = true ↔ acceptable c v o A) ∧ acceptable c v o B ∧
        ∀ (t : Fin q → Ω) (y : Fin B.1 → Ω), Joint.relation B.2.2.2 c t y →
          ProjectiveSections k (IntermediateField.adjoin k (Set.range y)))
    (ρ : E →+* AddMonoid.End (G × G))
    (ker : ∀ y, ρ y = 0 → ∃ z, y = level (4*m) • z)
    (σ : Γ → G ≃+ G) (γ : Γ → E ≃+* E)
    (compat : ∀ a f x, ρ (γ a f) x =
      ((σ a).prodCongr (σ a)) (ρ f (((σ a).prodCongr (σ a)).symm x)))
    (gadj : ∀ a f, γ a (star f) = star (γ a f))
    (L : Subring R) [Module.Finite ℤ L.toAddSubgroup] (hs : ∀ z ∈ L, star z ∈ L)
    (ι : invariantRing γ →+* Matrix (Fin 4) (Fin 4) R)
    (inj : Function.Injective ι)
    (lift : ∀ M : Matrix (Fin 4) (Fin 4) R, (∀ i j, M i j ∈ L) → ∃ x, ι x = M)
    (integral : ∀ x i j, ι x i j ∈ L)
    (invol : ∀ x y : invariantRing γ, y.val = star x.val → ι y = (ι x)ᴴ)
    (etr : E →+ ℤ) (epos : ∀ y : E, y ≠ 0 → 0 < etr (star y * y))
    (rep : Matrix (Fin 4) (Fin 4) R →+* Module.End ℚ (Fin 4 → V))
    (act : ∀ M x i, rep M x i = ∑ j, M i j • x j)
    (detadj : ∀ M, (rep Mᴴ).det = (rep M).det)
    (hN : ∀ x : G, level (4*m) • x = 0) (hW : ∀ x : W, level (4*m) • x = 0)
    (α : H ≃+ G × G) (ew : H → H → W) (base : G × G →+ G × G →+ W)
    (standard : ∀ x y, base (α x) (α y) = ew x y)
    (weil : ∀ A x y, base (ρ A x) y = base x (ρ (star A) y))
    (Z : L → G →+ G) (hg : ∀ z a x, σ a (Z z x) = Z z (σ a x))
    (D : AddSubgroup ((V × V) × G))
    (onto : ∀ x : G, ∃ v, (v,x) ∈ D)
    (single : ∀ v x y, (v,x) ∈ D → (v,y) ∈ D → x = y)
    (hz : ∀ z : L, ∀ v x, (v,x) ∈ D → (skewModule z.val v,Z z x) ∈ D)
    (compare : ∀ U : invariantRing γ, ∀ v : Pairs V, ∀ x : G × G,
      (v.1,x.1) ∈ D → (v.2,x.2) ∈ D →
      let w := pack.symm (rep (ι U) (pack v))
      (w.1,(ρ U.val x).1) ∈ D ∧ (w.2,(ρ U.val x).2) ∈ D)
    (Valid : invariantRing γ → (H ≃+ G × G) → Prop)
    (criterion : ∀ B : invariantRing γ, ∀ β : H ≃+ G × G,
      star B.val = B.val → (rep (ι B)).det = 1 →
      (∃ M : Matrix (Fin 4) (Fin 4) R, (rep M).det = 1 ∧ ι B = Mᴴ*M) →
      (∀ x y, base (β x) (ρ B.val (β y)) = ew x y) → Valid B β)
    (traceR : R →+ ℝ) (sq : ∀ x : R, ‖x‖^2 = traceR (star x * x))
    (frame : ∀ B β, Valid B β → Fin q → k)
    (ok : ∀ B β h, valid (frame B β h))
    (stable : ∀ B β h (τ : k ≃ₐ[K] k), orbit (τ ∘ frame B β h) (frame B β h))
    (recognize : ∀ B C β δ (h : Valid B β) (h' : Valid C δ),
      orbit (frame B β h) (frame C δ h') →
      ∃ f : Eˣ, star (f:E) * C.val * (f:E) = B.val ∧ ∀ w, ρ (f:E) (β w) = δ w)
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    (hm : 0 < m)
    (hrank : 0 < finrank ℤ L.toAddSubgroup) (hcap : finrank ℤ L.toAddSubgroup ≤ 4*m^2)
    (unit : ‖(1:R)‖ = Real.sqrt (2*m))
    (embed : (Fin 4 → R) →+ U) (norm : ∀ x, energy x = ‖embed x‖^2)
    (discrete : DiscreteTopology (embed '' (fourIntegral L.toAddSubgroup : Set (Fin 4 → R))))
    {M : Type*} [AddCommGroup M] [Module L M]
    {e f : L} (he : e * e = e) (hf : f * f = f)
    (tr : L →+ ℤ) (inv : ∀ x, traceR (star x) = traceR x)
    (restriction : ∀ x : L, traceR x.val = (tr x : ℝ))
    (bremner : ∀ D : Coordinates (1 : L) (finrank ℤ L.toAddSubgroup), ∀ x,
      (∀ y, oppositeTrace D (op (x*y)) = 0) → ∀ y, IsNilpotent (x*y))
    (nil_trace : ∀ x, IsNilpotent x → tr x = 0)
    (estimate : ∀ s, EuclideanVolumeEstimate (finrank ℤ L.toAddSubgroup) s)
    (x y : L) (a : ℕ) (ha : 0 < a) (hx : f * x * e = x) (hyx : y * x = a • e)
    (hy : e * y * f = y) (hxy : x * y = a • f)
    {n g : ℕ} (hn : n ≤ g)
    (torsion : ∀ m : ℕ, 0 < m →
      {P : M | e • P = P ∧ m • P = 0}.Finite ∧
      {P : M | e • P = P ∧ m • P = 0}.ncard ≤ m ^ (2 * n))
    (divisible : ∀ m : ℕ, 0 < m → Function.Surjective (fun P : M => m • P)) :
    ∃ z : L, f * z * e = z ∧
      (∀ Q : M, f • Q = Q → ∃ P : M, e • P = P ∧ z • P = Q) ∧
      {P : M | e • P = P ∧ z • P = 0}.Finite ∧
      {P : M | e • P = P ∧ z • P = 0}.ncard ≤ candidateBound (4*m^2) g
        (computedCatalog (shortCap m (presentationBound one check (model_witness c check (projective_geometry c check geometry)) (4*m) d) ^ 2) (shortCap m (presentationBound one check (model_witness c check (projective_geometry c check geometry)) (4*m) d) ^ 3)) := by
  exact rosati_degree count c one hone K hc check deg hdeg red hred degree valid
    orbit qe (projective_geometry c check geometry) ρ ker σ γ compat gadj L hs ι inj lift
    integral invol etr epos rep act detadj hN hW α ew base standard weil Z hg D onto single
    hz compare Valid criterion traceR sq frame ok stable recognize hm hrank hcap
    unit embed norm discrete he hf tr inv restriction bremner nil_trace estimate
    x y a ha hx hyx hy hxy hn torsion divisible

end Q473Plus.Effect.Coleman

