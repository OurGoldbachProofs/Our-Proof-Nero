import Q484.Spectral.TargetAxioms
import Q484.Spectral.TargetGeometry

namespace Q484.Spectral
open Q484.Tensor Real Filter Topology
open scoped Classical
noncomputable section

variable {Γ : Type*} {Δ : Set (ℝ × ℝ) → ℝ}
    (targets : Set ImageTarget) (system : Γ → WholePlane Δ)

/-- ATG Proposition 3.3 on the pointed metric ultralimit, restricted to
the diagonal isometric flat.  The points p i 0 are the basepoints. -/
def isometricTargetLimit : Prop :=
  ∀ (T : ProbeStage (ℝ × ℝ) → ImageTarget) (a : ProbeStage (ℝ × ℝ) → ℝ)
    (p : ∀ i, ℝ × ℝ → (T i).Y), (∀ i, T i ∈ targets) → (∀ i, 0 < a i) →
    (∀ i u v, a i * (T i).dist (p i u) (p i v) ≤ cartesianLength u v) →
    (∀ u, ∀ i, a i * (T i).dist (p i 0) (p i u) ≤ cartesianLength 0 u) →
    ∀ U : Ultrafilter (ProbeStage (ℝ × ℝ)), (U : Filter (ProbeStage (ℝ × ℝ))) ≤ atTop →
    (∀ u v, Tendsto (fun i => a i * (T i).dist (p i u) (p i v))
      (U : Filter (ProbeStage (ℝ × ℝ))) (𝓝 (cartesianLength u v))) →
    ∃ γ, ∀ (S : Type) [Fintype S] (x : S → ℝ × ℝ) (hx : Function.Injective x)
      (ap : 0 < Δ (Set.range x)) (D : S → Type) [∀ s, Fintype (D s)]
      (V : (∀ s, D s) → ℂ), V ≠ 0 →
      Tendsto (fun i => a i * (T i).cost S (p i ∘ x) D V)
        (U : Filter (ProbeStage (ℝ × ℝ)))
        (𝓝 (Δ (Set.range x) * (log (((system γ).atSites S x hx ap).value D V) / log 2)))

theorem targetLimit_normalized (lim : isometricTargetLimit targets system) :
    NormalizedProbeLimit (targetImages targets) Δ system := by
  intro f hf U hU hd
  have rep : ∀ i, ∃ T : ImageTarget, T ∈ targets ∧ ∃ a p, T.realizes (f i) a p := hf
  choose T ht using rep
  choose a p hp using fun i => (ht i).2
  have short (i) (u v : ℝ × ℝ) :
      a i * (T i).dist (p i u) (p i v) ≤ cartesianLength u v :=
    (hp i).metric u v |>.symm.le.trans ((f i).short u v)
  obtain ⟨γ,hγ⟩ := lim T a p (fun i => (ht i).1) (fun i => (hp i).positive)
    short (fun u i => short i 0 u) U hU (fun u v => by
      simpa only [fun i => (hp i).metric u v] using hd u v)
  refine ⟨γ,?_⟩
  intro S _ x hx ap D _ V hv
  have eq : (fun i => (f i).cost S x D V) =
      (fun i => a i * (T i).cost S (p i ∘ x) D V) :=
    funext fun i => (hp i).value S x D V
  rw [eq]
  exact hγ S x hx ap D V hv

end
end Q484.Spectral
