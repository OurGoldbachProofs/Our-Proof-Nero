import Q484.Local.IncidenceMap
import Q484.Local.IncidenceDimension

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Local
noncomputable section
universe u

variable {K : Type u} [Field K]

/-- One affine target open suffices. Only its inverse image needs to be
covered. The ring maps describe the restrictions of the given morphism. -/
theorem incidence_nonDense {X Y : Scheme.{u}} (f : X ⟶ Y)
    {B : Type u} [CommRing B] [Algebra K B] [IsDomain B]
    (v : Spec (.of B) ⟶ Y) [IsOpenImmersion v]
    {δ : Type*} [Fintype δ] (R : δ → Type u) [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)]
    (w : ∀ i, Spec (.of (R i)) ⟶ X) (φ : ∀ i, B →ₐ[K] R i)
    (comm : ∀ i, w i ≫ f = Spec.map (CommRingCat.ofHom (φ i).toRingHom) ≫ v)
    (cover : ∀ x : X, f x ∈ Set.range v → ∃ i, x ∈ Set.range (w i))
    (dim : ∀ i, Algebra.trdeg K (R i) < Algebra.trdeg K B) :
    closure (Set.range f) ≠ Set.univ := by
  obtain ⟨a, _, _, he, hn⟩ := incidenceCoverEquation R φ dim
  let U : Set (Spec (.of B)) := (PrimeSpectrum.zeroLocus ({a} : Set B))ᶜ
  have ho : IsOpen U := (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
  have hu : U.Nonempty := Set.ssubset_univ_iff_nonempty_compl.mp (lt_of_le_of_ne (Set.subset_univ _) hn)
  intro hall
  have hd : Dense (Set.range f) := dense_iff_closure_eq.mpr hall
  obtain ⟨_, ⟨x, rfl⟩, b, hb, eq⟩ :=
    hd.exists_mem_open (v.isOpenEmbedding.isOpenMap U ho) (hu.image v)
  obtain ⟨i, y, rfl⟩ := cover x ⟨b, eq⟩
  have hcomp : f (w i y) = v (PrimeSpectrum.comap (φ i).toRingHom y) :=
    congrArg (fun g : Spec (.of (R i)) ⟶ Y => g y) (comm i)
  have eb := v.isOpenEmbedding.injective (eq.trans hcomp)
  apply hb
  apply he
  apply subset_closure
  exact Set.mem_iUnion.mpr ⟨i, y, eb.symm⟩

variable {A E : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A]
    (κ : Type) [Finite κ] (j : E ⟶ A)

def torsionTupleSupports : Set (incidencePower κ A).left :=
  {z | ∃ t : κ → (fieldSource K ⟶ A), (∀ i, IsOfFinOrder (t i)) ∧
    pointSupport (incidencePower κ A) (Pi.lift t) = z}

theorem incidence_good_tuple
    (hd : Dense (torsionTupleSupports (A := A) κ))
    (hn : closure (Set.range (incidenceMap κ j).left) ≠ Set.univ) :
    ∃ t : κ → (fieldSource K ⟶ A), (∀ i, IsOfFinOrder (t i)) ∧
      pointSupport (incidencePower κ A) (Pi.lift t) ∉ closure (Set.range (incidenceMap κ j).left) ∧
      ∀ x : fieldSource K ⟶ A, ∃ i, ∀ y : fieldSource K ⟶ E, y ≫ j ≠ t i * x := by
  obtain ⟨_, ⟨t, ht, rfl⟩, h⟩ :=
    hd.exists_mem_open isClosed_closure.isOpen_compl (Set.ssubset_univ_iff_nonempty_compl.mp (lt_of_le_of_ne (Set.subset_univ _) hn))
  refine ⟨t, ht, h, fun x => ?_⟩
  by_contra! hx
  exact h (subset_closure (incidenceMap_bad_support j t ⟨x, hx⟩))

/-- Avoidance of the image on the underlying scheme persists over every
nonempty test scheme, in particular after any field extension. -/
theorem incidence_good_after_pullback (t : κ → (fieldSource K ⟶ A))
    (ht : pointSupport (incidencePower κ A) (Pi.lift t) ∉
      closure (Set.range (incidenceMap κ j).left))
    {T : Over (Spec (.of K))} (b : T ⟶ fieldSource K) [Nonempty T.left]
    (x : T ⟶ A) : ∃ i, ∀ y : T ⟶ E, y ≫ j ≠ (b ≫ t i) * x := by
  by_contra! hx
  obtain ⟨z, hz⟩ := (incidenceMap_range j (fun i => b ≫ t i)).mpr ⟨x, hx⟩
  change z ≫ incidenceMap κ j = Pi.lift (fun i => b ≫ t i) at hz
  have hb : z ≫ incidenceMap κ j = b ≫ Pi.lift t := by
    rw [hz]
    apply Pi.hom_ext
    intro i
    rw [Pi.lift_comp_π, Category.assoc, Pi.lift_comp_π]
  obtain ⟨u⟩ := (inferInstance : Nonempty T.left)
  have he : (incidenceMap κ j).left (z.left u) = (Pi.lift t).left (b.left u) :=
    congrArg (fun f : T ⟶ incidencePower κ A => f.left u) hb
  have hbu : b.left u = (⊥ : PrimeSpectrum K) := Subsingleton.elim (α := PrimeSpectrum K) _ _
  rw [hbu] at he
  exact ht (subset_closure ⟨z.left u, he⟩)
theorem incidence_good_tuple_of_dimension
    {B : Type u} [CommRing B] [Algebra K B] [IsDomain B]
    (v : Spec (.of B) ⟶ (incidencePower κ A).left) [IsOpenImmersion v]
    {δ : Type*} [Fintype δ] (R : δ → Type u) [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)]
    (w : ∀ i, Spec (.of (R i)) ⟶ (A ⨯ incidencePower κ E).left)
    (φ : ∀ i, B →ₐ[K] R i)
    (comm : ∀ i, w i ≫ (incidenceMap κ j).left =
      Spec.map (CommRingCat.ofHom (φ i).toRingHom) ≫ v)
    (cover : ∀ x, (incidenceMap κ j).left x ∈ Set.range v → ∃ i, x ∈ Set.range (w i))
    (dim : ∀ i, Algebra.trdeg K (R i) < Algebra.trdeg K B)
    (hd : Dense (torsionTupleSupports (A := A) κ)) :
    ∃ t : κ → (fieldSource K ⟶ A), (∀ i, IsOfFinOrder (t i)) ∧
      pointSupport (incidencePower κ A) (Pi.lift t) ∉ closure (Set.range (incidenceMap κ j).left) ∧
      ∀ x : fieldSource K ⟶ A, ∃ i, ∀ y : fieldSource K ⟶ E, y ≫ j ≠ t i * x :=
  incidence_good_tuple κ j hd (incidence_nonDense (incidenceMap κ j).left v R w φ comm cover dim)

end
end Q484.Local
