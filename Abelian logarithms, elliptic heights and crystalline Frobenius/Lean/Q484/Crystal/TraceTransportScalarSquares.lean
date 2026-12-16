import Q484.Crystal.TraceTransportScalarPoints
import Q484.Crystal.TraceTransportScalarRings

namespace Q484.Crystal
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (D₀ : Ideal R) (D₁ : Ideal S) (A W : WeierstrassCurve.Affine R)

local notation "A₁" => A.map (algebraMap R S)
local notation "W₁" => W.map (algebraMap R S)
local notation "U₁" => WeierstrassCurve.Affine.CoordinateRing A₁
local notation "U₂" => WeierstrassCurve.Affine.CoordinateRing W₁

set_option maxHeartbeats 4000000 in
theorem trace_transport_scalar_squares (hD : D₀.map (algebraMap R S) ≤ D₁) (q : ℕ)
    (gU : TraceFrobU D₀ A W q → (W.CoordinateRing →ₐ[R] A.CoordinateRing))
    (hgU : ∀ i, gU i (traceFrobX W) = i.val.1 ∧ gU i (traceFrobY W) = i.val.2)
    (gV : TraceFrobV D₀ A W q → (pdInfinityRing W →ₐ[R] pdInfinityRing A))
    (hgV : ∀ i, gV i (traceFrobT W) = i.val.1 ∧ gV i (traceFrobZ W) = i.val.2)
    (GU : TraceFrobU D₁ A₁ W₁ q → (U₂ →ₐ[S] U₁))
    (hGU : ∀ j, GU j (traceFrobX W₁) = j.val.1 ∧ GU j (traceFrobY W₁) = j.val.2)
    (GV : TraceFrobV D₁ A₁ W₁ q → (pdInfinityRing W₁ →ₐ[S] pdInfinityRing A₁))
    (hGV : ∀ j, GV j (traceFrobT W₁) = j.val.1 ∧ GV j (traceFrobZ W₁) = j.val.2) :
    ∃ (fU : A.CoordinateRing →ₐ[R] U₁) (fV : pdInfinityRing A →ₐ[R] pdInfinityRing A₁)
      (fT : pdAffineIntersection A →ₐ[R] pdAffineIntersection A₁)
      (hU : W.CoordinateRing →ₐ[R] U₂) (hV : pdInfinityRing W →ₐ[R] pdInfinityRing W₁)
      (hT : pdAffineIntersection W →ₐ[R] pdAffineIntersection W₁)
      (kU : TraceFrobU D₀ A W q → TraceFrobU D₁ A₁ W₁ q)
      (kV : TraceFrobV D₀ A W q → TraceFrobV D₁ A₁ W₁ q),
      (∀ a, fT (algebraMap A.CoordinateRing (pdAffineIntersection A) a) =
        algebraMap U₁ (pdAffineIntersection A₁) (fU a)) ∧
      (∀ b, fT (traceTransportOverlapMap A b) = traceTransportOverlapMap A₁ (fV b)) ∧
      (∀ a, hT (algebraMap W.CoordinateRing (pdAffineIntersection W) a) =
        algebraMap U₂ (pdAffineIntersection W₁) (hU a)) ∧
      (∀ b, hT (traceTransportOverlapMap W b) = traceTransportOverlapMap W₁ (hV b)) ∧
      (∀ i, fU.comp (gU i) = ((GU (kU i)).restrictScalars R).comp hU) ∧
      ∀ i, fV.comp (gV i) = ((GV (kV i)).restrictScalars R).comp hV := by
  obtain ⟨fU,fV,fT,fx,fy,ft,fz,fu,fv⟩ := trace_transport_scalar_rings A S
  obtain ⟨hU,hV,hT,hx,hy,ht,hz,hu,hv⟩ := trace_transport_scalar_rings W S
  obtain ⟨kU,ku⟩ := trace_transport_scalar_points_u D₀ D₁ hD A W A₁ W₁ rfl q
    fU ⟨fx,fy⟩ hU ⟨hx,hy⟩ gU hgU GU hGU
  obtain ⟨kV,kv⟩ := trace_transport_scalar_points_v D₀ D₁ hD A W A₁ W₁ rfl q
    fV ⟨ft,fz⟩ hV ⟨ht,hz⟩ gV hgV GV hGV
  exact ⟨fU,fV,fT,hU,hV,hT,kU,kV,fu,fv,hu,hv,ku,kv⟩

set_option maxHeartbeats 4000000 in
theorem trace_transport_scalar_squares_coords (hD : D₀.map (algebraMap R S) ≤ D₁) (q : ℕ)
    (gU : TraceFrobU D₀ A W q → (W.CoordinateRing →ₐ[R] A.CoordinateRing))
    (hgU : ∀ i, gU i (traceFrobX W) = i.val.1 ∧ gU i (traceFrobY W) = i.val.2)
    (gV : TraceFrobV D₀ A W q → (pdInfinityRing W →ₐ[R] pdInfinityRing A))
    (hgV : ∀ i, gV i (traceFrobT W) = i.val.1 ∧ gV i (traceFrobZ W) = i.val.2)
    (GU : TraceFrobU D₁ A₁ W₁ q → (U₂ →ₐ[S] U₁))
    (hGU : ∀ j, GU j (traceFrobX W₁) = j.val.1 ∧ GU j (traceFrobY W₁) = j.val.2)
    (GV : TraceFrobV D₁ A₁ W₁ q → (pdInfinityRing W₁ →ₐ[S] pdInfinityRing A₁))
    (hGV : ∀ j, GV j (traceFrobT W₁) = j.val.1 ∧ GV j (traceFrobZ W₁) = j.val.2) :
    ∃ (fU : A.CoordinateRing →ₐ[R] U₁) (fV : pdInfinityRing A →ₐ[R] pdInfinityRing A₁)
      (fT : pdAffineIntersection A →ₐ[R] pdAffineIntersection A₁)
      (hU : W.CoordinateRing →ₐ[R] U₂) (hV : pdInfinityRing W →ₐ[R] pdInfinityRing W₁)
      (hT : pdAffineIntersection W →ₐ[R] pdAffineIntersection W₁)
      (kU : TraceFrobU D₀ A W q → TraceFrobU D₁ A₁ W₁ q)
      (kV : TraceFrobV D₀ A W q → TraceFrobV D₁ A₁ W₁ q),
      fU (traceFrobX A) = traceFrobX A₁ ∧
      fU (traceFrobY A) = traceFrobY A₁ ∧
      fV (traceFrobT A) = traceFrobT A₁ ∧
      fV (traceFrobZ A) = traceFrobZ A₁ ∧
      hU (traceFrobX W) = traceFrobX W₁ ∧
      hU (traceFrobY W) = traceFrobY W₁ ∧
      hV (traceFrobT W) = traceFrobT W₁ ∧
      hV (traceFrobZ W) = traceFrobZ W₁ ∧
      (∀ a, fT (algebraMap A.CoordinateRing (pdAffineIntersection A) a) =
        algebraMap U₁ (pdAffineIntersection A₁) (fU a)) ∧
      (∀ b, fT (traceTransportOverlapMap A b) = traceTransportOverlapMap A₁ (fV b)) ∧
      (∀ a, hT (algebraMap W.CoordinateRing (pdAffineIntersection W) a) =
        algebraMap U₂ (pdAffineIntersection W₁) (hU a)) ∧
      (∀ b, hT (traceTransportOverlapMap W b) = traceTransportOverlapMap W₁ (hV b)) ∧
      (∀ i, fU.comp (gU i) = ((GU (kU i)).restrictScalars R).comp hU) ∧
      ∀ i, fV.comp (gV i) = ((GV (kV i)).restrictScalars R).comp hV := by
  obtain ⟨fU,fV,fT,fx,fy,ft,fz,fu,fv⟩ := trace_transport_scalar_rings A S
  obtain ⟨hU,hV,hT,hx,hy,ht,hz,hu,hv⟩ := trace_transport_scalar_rings W S
  obtain ⟨kU,ku⟩ := trace_transport_scalar_points_u D₀ D₁ hD A W A₁ W₁ rfl q
    fU ⟨fx,fy⟩ hU ⟨hx,hy⟩ gU hgU GU hGU
  obtain ⟨kV,kv⟩ := trace_transport_scalar_points_v D₀ D₁ hD A W A₁ W₁ rfl q
    fV ⟨ft,fz⟩ hV ⟨ht,hz⟩ gV hgV GV hGV
  exact ⟨fU,fV,fT,hU,hV,hT,kU,kV,fx,fy,ft,fz,hx,hy,ht,hz,fu,fv,hu,hv,ku,kv⟩

end Q484.Crystal

