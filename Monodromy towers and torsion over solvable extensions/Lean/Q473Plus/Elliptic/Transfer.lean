import Q473Plus.Elliptic.Exact
import Q473Plus.Elliptic.Bounded

noncomputable section
namespace Q473Plus.Elliptic.Theta
open Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

def tracePart : Triple ℤ_[p] →ₗ[ℤ_[p]] Triple ℚ_[p] :=
  includeTriple.comp (scale ℤ_[p] (2 : ℤ_[p]))

def traceModule (C : Chart ℤ_[p] G) (H : Subgroup G) :=
  (moduleOf C H).map tracePart

theorem trace_bracket (x y : Triple ℤ_[p]) :
    bracket ℤ_[p] (tracePart x) (tracePart y) =
      tracePart ((2 : ℤ_[p]) • bracket ℤ_[p] x y) := by
  change comm (includeTriple ((2 : ℤ_[p]) • x)) (includeTriple ((2 : ℤ_[p]) • y)) =
    includeTriple ((2 : ℤ_[p]) • ((2 : ℤ_[p]) • comm x y))
  have h2 : ((2 : ℤ_[p]) : ℚ_[p]) = 2 := by
    simpa using (PadicInt.coe_natCast (p := p) 2)
  have natural (u v : Triple ℤ_[p]) :
      comm (includeTriple u) (includeTriple v) = includeTriple (comm u v) := by
    ext <;> simp [includeTriple,comm,h2]
  rw [natural]
  apply congrArg includeTriple
  ext <;> simp [comm] <;> ring

theorem transfer (L : Submodule ℤ_[p] (Triple ℤ_[p])) :
    bracketSpan (bracket ℤ_[p]) (L.map tracePart) =
      (times (2 : ℤ_[p]) (D L)).map tracePart := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨_,mem_times.mpr ⟨_,inD hx hy,rfl⟩,(trace_bracket x y).symm⟩
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact Submodule.subset_span ⟨tracePart x,⟨x,hx,rfl⟩,tracePart y,⟨y,hy,rfl⟩,
      trace_bracket x y⟩

theorem transfer_step (C : Chart ℤ_[p] G) (H : Subgroup G)
    (small : ∀ x ∈ moduleOf C H, ∀ y ∈ moduleOf C H, (p : ℤ_[p]) ∣ 2 * pairing x y) :
    traceModule C ⁅⁅H,H⁆,⁅H,H⁆⁆ =
      bracketSpan (bracket ℤ_[p]) (traceModule C ⁅H,H⁆) := by
  have jac : (p : ℤ_[p]) ∈ Ring.jacobson ℤ_[p] := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal,PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.subset_span (Set.mem_singleton _)
  have fg : (moduleOf C ⁅H,H⁆).FG := IsNoetherian.noetherian _
  unfold traceModule
  rw [transfer,exact_step C ⁅H,H⁆ _ jac fg (powerful C H _ small)]

end Q473Plus.Elliptic.Theta
