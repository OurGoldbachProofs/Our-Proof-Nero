import Q473Plus.Volume.Resolved
import Q473Plus.Volume.Truncate

namespace Q473Plus.Volume.Cartier

variable {A M I ι : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    {R : I → Type} [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)]
    [∀ i, IsDomain (R i)]

/-- Construct the maps in the dimension estimate from local coordinates.
A is the space of source sections and M the space of logarithmic forms.
The regular target is cut out inside M by the full boundary. -/
noncomputable def cartierRestrictions {J : Type} {S : J → Type}
    [∀ j, CommRing (S j)] [∀ j, Algebra ℂ (S j)]
    (m : ℕ) (chart : ∀ i, A →ₗ[ℂ] R i) (logChart : ∀ j, M →ₗ[ℂ] S j)
    (center : J → I) (pullRing : ∀ j, R (center j) →+* S j)
    (x : ι → ∀ i, R i) (hx : ∀ v i, x v i ≠ 0)
    (W : ∀ v, Submodule ℂ (∀ i, Fibre (x v) i))
    [∀ v, FiniteDimensional ℂ (W v)]
    (aux : ∀ v j, j < m → ∀ i, Fibre (x v) i)
    (haux : ∀ v j hj i, Function.Injective
      (fun z : Fibre (x v) i => aux v j hj i * z))
    (matching : ∀ v j hj (s : globalVanishing chart (x v) j),
      restrictionTuple chart (x v) (hx v) j (aux v j hj) s ∈ W v)
    (t b : ∀ j, S j) (ray : J → Ray) {ε : ℚ} (hε : 0 ≤ ε) (k : J → ℕ)
    (hk : ∀ i, (k i : ℚ) = m * (ray i).fixedPart ε)
    (hb : ∀ i, t i ^ k i ∣ b i)
    (hmark : ∀ j, (ray j).marked ε → ∃ v, t j ∣ pullRing j (x v (center j)))
    (pull : A →ₗ[ℂ] M) (hinj : Function.Injective pull)
    (transition : ∀ j s, logChart j (pull s) = b j * pullRing j (chart (center j) s)) :
    Restrictions ι m := by
  let F := fun v => globalVanishing chart (x v)
  let f : ∀ v j, j < m → F v j →ₗ[ℂ] W v := fun v j hj =>
    (restrictionTuple chart (x v) (hx v) j (aux v j hj)).codRestrict (W v)
      (matching v j hj)
  have hf (v : ι) (j : ℕ) (hj : j < m) (s : F v j) (hs : f v j hj s = 0) :
      s.val ∈ F v (j+1) := by
    apply (tuple_zero_iff chart (x v) (hx v) j (aux v j hj) (haux v j hj) s).mp
    exact congrArg (fun z : W v => z.val) hs
  let U := ⨅ v, F v (min m m)
  let P := globalVanishing logChart t m
  have into (s : U) : pull s.val ∈ P := by
    have hmem : s.val ∈ ⨅ v, F v m := by
      have h : U ≤ ⨅ v, F v m := by simp [U]
      exact h s.property
    exact resolved_survival m chart logChart x center pullRing t b ray hε k hk hb
      hmark pull transition s.val ((Submodule.mem_iInf _).mp hmem)
  let ext : U →ₗ[ℂ] P := (pull.comp U.subtype).codRestrict P into
  have hext : Function.Injective ext := by
    intro s s' he
    exact Subtype.ext (hinj (congrArg (fun z : P => z.val) he))
  exact restrictionsOfFiltrations (fun v j => F v (min j m))
    (boundedRestriction F m f) (boundedRestriction_exact F m f hf) m ext hext

end Q473Plus.Volume.Cartier
