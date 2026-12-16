import Q484.Curve.MultiFactorFixedAxes
import Q484.Curve.MultiFactorLogs
import Q484.Curve.MixedExistence

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped Classical CategoryTheory.MonObj
noncomputable section
variable {K J : Type} [Field K] [Fintype J] (A : J → AbelianVariety K)
    (r : J → ℕ) (x : ∀ j, Fin (r j) → (A j).points)

variable (G : Type*) [Group G] [∀ j, DistribMulAction G (A j).points]
def fixedIndependentEndRows : Prop :=
  ∀ j (f g : Fin (r j) → ((A j).variety ⟶ (A j).variety))
    [∀ i, IsMonHom (f i)] [∀ i, IsMonHom (g i)],
    (∀ i (σ : G) t, geomPointHom (A j) (A j) (f i) (σ • t) = σ • geomPointHom (A j) (A j) (f i) t) →
    (∀ i (σ : G) t, geomPointHom (A j) (A j) (g i) (σ • t) = σ • geomPointHom (A j) (A j) (g i) t) →
    ∀ a : ℕ, 0 < a →
    (∑ i, geomPointHom (A j) (A j) (f i) (a • x j i)) =
      (∑ i, geomPointHom (A j) (A j) (g i) (a • x j i)) →
    ∀ i, geomPointHom (A j) (A j) (f i) = geomPointHom (A j) (A j) (g i)

def fixedOrthogonalFactors : Prop :=
  ∀ i j, i ≠ j → ∀ f : (A i).variety ⟶ (A j).variety, ∀ [IsMonHom f],
    (∀ (σ : G) t, geomPointHom (A i) (A j) f (σ • t) = σ • geomPointHom (A i) (A j) f t) →
    geomPointHom (A i) (A j) f = 0

set_option maxHeartbeats 1800000 in
theorem mixedFixedSeparation (ho : fixedOrthogonalFactors A G) (hi : fixedIndependentEndRows A r x G)
    (P : AbelianVariety K) (π : ∀ s : Σ j, Fin (r j), P.variety ⟶ (A s.1).variety)
    [∀ s, IsMonHom (π s)]
    (h : IsLimit (Fan.mk (f := fun s : Σ j, Fin (r j) => (A s.1).variety) P.variety π))
    [DistribMulAction G P.points]
    (hp : ∀ (σ : G) (x : P.points) s, geomPointHom P (A s.1) (π s) (σ • x) = σ • geomPointHom P (A s.1) (π s) x)
    (z : P.points) (hz : ∀ s, z.toMul ≫ π s = (x s.1 s.2).toMul)
    (f g : P.variety ⟶ P.variety) [IsMonHom f] [IsMonHom g]
    (ef : ∀ σ : G, ∀ t, mapPoints P P f (σ • t) = σ • mapPoints P P f t)
    (eg : ∀ σ : G, ∀ t, mapPoints P P g (σ • t) = σ • mapPoints P P g t)
    (a : ℕ) (ha : 0 < a)
    (he : (a • z).toMul ≫ f = (a • z).toMul ≫ g) (y : P.points) :
    y.toMul ≫ f = y.toMul ≫ g := by
  obtain ⟨u,hu,eu,hs⟩ := mixedFixedAxes (fun s : Σ j, Fin (r j) => A s.1) P π h G hp
  apply Fan.IsLimit.hom_ext h
  intro s
  let j := s.1
  let q (w : P.variety ⟶ P.variety) [IsMonHom w] (i : Fin (r j)) :=
    u ⟨j,i⟩ ≫ w ≫ π s
  have hq (w : P.variety ⟶ P.variety) [IsMonHom w] (i : Fin (r j)) :
      IsMonHom (q w i) := by unfold q; infer_instance
  have middle (w : P.variety ⟶ P.variety) [IsMonHom w]
      (ew : ∀ σ : G, ∀ t, mapPoints P P w (σ • t) = σ • mapPoints P P w t)
      (k : Σ j, Fin (r j)) (σ : G) (t : (A k.1).points) :
      geomPointHom (A k.1) (A j) (u k ≫ w ≫ π s) (σ • t) =
        σ • geomPointHom (A k.1) (A j) (u k ≫ w ≫ π s) t := by
    have eq (b : (A k.1).points) : geomPointHom (A k.1) (A j) (u k ≫ w ≫ π s) b =
        geomPointHom P (A s.1) (π s) (mapPoints P P w (geomPointHom (A k.1) P (u k) b)) := by
      apply Additive.toMul.injective
      change b.toMul ≫ u k ≫ w ≫ π s = ((b.toMul ≫ u k) ≫ w) ≫ π s
      simp only [Category.assoc]
    rw [eq,eq,eu,ew,hp]
  have expand (w : P.variety ⟶ P.variety) [IsMonHom w]
      (ew : ∀ σ : G, ∀ t, mapPoints P P w (σ • t) = σ • mapPoints P P w t) (t : P.points) :
      geomPointHom P (A j) (w ≫ π s) t = ∑ i, geomPointHom (A j) (A j) (q w i)
        (geomPointHom P (A j) (π ⟨j,i⟩) t) := by
    conv_lhs => rw [← hs t]
    rw [map_sum, Fintype.sum_sigma, Finset.sum_eq_single j]
    · apply Finset.sum_congr rfl
      intro i _
      apply Additive.toMul.injective
      change ((t.toMul ≫ π ⟨j,i⟩) ≫ u ⟨j,i⟩) ≫ w ≫ π s =
        (t.toMul ≫ π ⟨j,i⟩) ≫ u ⟨j,i⟩ ≫ w ≫ π s
      rw [Category.assoc]
    · intro k _ hk
      apply Finset.sum_eq_zero
      intro i _
      have hzero := DFunLike.congr_fun (ho k j hk (u ⟨k,i⟩ ≫ w ≫ π s) (middle w ew ⟨k,i⟩))
        (geomPointHom P (A k) (π ⟨k,i⟩) t)
      apply Additive.toMul.injective
      change ((t.toMul ≫ π ⟨k,i⟩) ≫ u ⟨k,i⟩) ≫ w ≫ π s = _
      rw [Category.assoc]
      exact congrArg Additive.toMul hzero
    · simp
  have e : geomPointHom P (A j) (f ≫ π s) (a • z) =
      geomPointHom P (A j) (g ≫ π s) (a • z) := by
    apply Additive.toMul.injective
    change (a • z).toMul ≫ f ≫ π s = (a • z).toMul ≫ g ≫ π s
    rw [← Category.assoc, he, Category.assoc]
  have hz' (i : Fin (r j)) : geomPointHom P (A j) (π ⟨j,i⟩) (a • z) = a • x j i := by
    rw [map_nsmul]
    exact congrArg (fun v : (A j).points => a • v) (congrArg Additive.ofMul (hz ⟨j,i⟩))
  rw [expand f ef, expand g eg] at e
  simp_rw [hz'] at e
  have eq := hi j (q f) (q g) (fun i => middle f ef ⟨j,i⟩) (fun i => middle g eg ⟨j,i⟩) a ha e
  change (y.toMul ≫ f) ≫ π s = (y.toMul ≫ g) ≫ π s
  rw [Category.assoc, Category.assoc]
  apply Additive.ofMul.injective
  change geomPointHom P (A j) (f ≫ π s) y = geomPointHom P (A j) (g ≫ π s) y
  rw [expand f ef, expand g eg]
  exact Finset.sum_congr rfl fun i _ => DFunLike.congr_fun (eq i) _

attribute [local instance] schemePointZariski
set_option maxHeartbeats 1800000 in
theorem multiFactorFixedLogs [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (ho : fixedOrthogonalFactors A G) (hi : fixedIndependentEndRows A r x G)
    (fixed : ∀ j i (σ : G), σ • x j i = x j i)
    (P : AbelianVariety K) (π : ∀ s : Σ j, Fin (r j), P.variety ⟶ (A s.1).variety)
    [∀ s, IsMonHom (π s)]
    (h : IsLimit (Fan.mk (f := fun s : Σ j, Fin (r j) => (A s.1).variety) P.variety π))
    [DistribMulAction G P.points]
    (hp : ∀ (σ : G) (t : P.points) s, geomPointHom P (A s.1) (π s) (σ • t) = σ • geomPointHom P (A s.1) (π s) t)
    (cont : ∀ σ : G, Continuous (fun t : P.points => σ • t))
    (orbit : ∀ (f : P.variety ⟶ P.variety) [IsMonHom f],
      (Set.range (fun σ : G => conjugateAdd σ (mapPoints P P f))).Finite ∧
      ∀ σ : G, ∃ (g : P.variety ⟶ P.variety) (_ : IsMonHom g),
        mapPoints P P g = conjugateAdd σ (mapPoints P P f))
    (ff : ∀ P : AbelianVariety K, P.MilneFiniteFlat)
    (polar : ∀ (P B : AbelianVariety K) (i : B.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (T : AbelianVariety K) (φ : P.variety ⟶ T.variety),
      IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (main : allPlacesAbelianLogarithm) (p : ℕ) [Fact p.Prime]
    {L : Type} [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L]
    [Algebra K L] [NormedAlgebra ℚ_[p] L] (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    {d : J → ℕ} (D : ∀ j, (A j).parameters (Fin (d j))) (hg : ∀ j, (A j).goodParameters (D j))
    (log : ∀ j, (A j).points →+ (Fin (d j) → L)) (hl : ∀ j, (A j).normalizedLog p (D j) (log j)) :
    AlgebraicIndependent K (fun s : Σ j, Fin (r j) × Fin (d j) => log s.1 (x s.1 s.2.1) s.2.2) := by
  let B := fun s : Σ j, Fin (r j) => A s.1
  let z : P.points := Additive.ofMul (Fan.IsLimit.lift h (fun s => (x s.1 s.2).toMul))
  have hz : ∀ s, z.toMul ≫ π s = (x s.1 s.2).toMul :=
    fun s => Fan.IsLimit.fac h (fun t => (x t.1 t.2).toMul) s
  have hf : ∀ σ : G, σ • z = z := by
    intro σ
    apply (mixedPointEquiv B P π h).injective
    funext s
    have eq : geomPointHom P (A s.1) (π s) z = x s.1 s.2 := congrArg Additive.ofMul (hz s)
    exact (hp σ z s).trans ((congrArg (fun t : (A s.1).points => σ • t) eq).trans
      ((fixed s.1 s.2 σ).trans eq.symm))
  have hdense := cyclicDense_of_fixed_separation P z G hf cont orbit (ff P) (polar P)
    (mixedFixedSeparation A r x G ho hi P π h hp z hz)
  have hi' := mixedLogs B P π h main p hd (d := fun s => d s.1)
    (fun s => D s.1) (fun s => hg s.1) (fun s => log s.1) (fun s => hl s.1)
    (fun s => x s.1 s.2) z hdense hz
  let e : (Σ j, Fin (r j) × Fin (d j)) → (Σ s : Σ j, Fin (r j), Fin (d s.1)) :=
    fun s => ⟨⟨s.1,s.2.1⟩,s.2.2⟩
  have he : Function.Injective e :=
    Function.LeftInverse.injective (g := fun s => ⟨s.1.1,s.1.2,s.2⟩) (fun _ => rfl)
  exact hi'.comp e he

end
end Q484.Curve
