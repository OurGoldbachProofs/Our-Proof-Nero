import Q484.CrystalFull.TransportPathEndpoint
import Q484.CrystalFull.TransportTruncHomotopy
import Q484.Crystal.TraceTransportAtlasCover

namespace Q484.Crystal
open Polynomial KaehlerDifferential
universe u
variable {R S B : Type u} [CommRing R] [CommRing S] [CommRing B] [Algebra R S] [Algebra R B]
  (δ : Derivation R S S) {N : ℕ} {J : Type*}
  {E : PrimitiveSystem R B S J} {I : Ideal S} {h : DividedPowers I}
  {pos : 0 < N} {hN : (N:S) = 0}
local notation "A" => AdjoinRoot (X^N : S[X])
local notation "t" => AdjoinRoot.root (X^N : S[X])
set_option maxHeartbeats 900000

theorem transport_path_homotopy (P : TraceChartSystem E I h pos hN)
    (i j : J) (hc : ∀ x ∈ I, compatiblePD R h x)
    (w : Ω[B⁄R]) (span : ∀ a : Ω[B⁄R], ∃ b : B, b • w = a)
    (a b : Ω[B⁄R]) :
    ∃ x, δ x = E.integral i j a * δ.liftKaehlerDifferential (E.pull j b) -
      E.integral i j b * δ.liftKaehlerDifferential (E.pull i a) := by
  let f := P.atlas.path i
  let s := P.atlas.ev i i
  let e := P.atlas.ev i j
  obtain ⟨d,hd⟩ := transport_coeff_truncated δ N
  let r := (traceRootDeriv hN).restrictScalars R
  obtain ⟨F,hF,mF⟩ := transport_path_direction f r
  obtain ⟨G,hG,mG⟩ := transport_path_direction f d
  have eq : F = traceTruncForm hN f := by
    apply LinearMap.ext
    intro u
    refine kahler_add_ext F _ ?_ u
    intro x y
    rw [hF]
    exact (trace_trunc_form_pair hN f x y).symm
  have comm (x : A) : d (r x) = r (d x) := transport_trunc_comm δ hN d hd x
  have closed := transport_path_closed f d r comm
    w (fun x => span (D R B x)) G F hG hF
  have wedge : G a * F b = F a * G b := by
    obtain ⟨x,rfl⟩ := span a
    obtain ⟨y,rfl⟩ := span b
    rw [mF x,mF y,mG x,mG y]
    ring
  have endpoint (k : J) (u : Ω[B⁄R]) :
      δ.liftKaehlerDifferential (E.pull k u) =
        P.atlas.ev i k (G u) + P.atlas.ev i k (F u) * δ (P.atlas.ev i k t) := by
    rw [eq]
    refine transport_path_endpoint δ hN d hd f G hG (P.atlas.ev i k) (E.pull k) ?_ u
    intro x y
    unfold f
    rw [P.atlas.target,P.atlas.target,P.pair]
  have hs := endpoint i a
  rw [P.atlas.zero,map_zero,mul_zero,add_zero] at hs
  obtain ⟨x,hx⟩ := transport_trunc_homotopy δ h pos hN d hd s e (P.atlas.zero i)
    (P.atlas.mem i j) (hc _ (P.atlas.mem i j)) (F a) (F b) (G a) (G b)
    (closed a) (closed b) wedge
  refine ⟨x,?_⟩
  rw [endpoint j b,hs,P.ei]
  rw [eq] at hx ⊢
  change δ x = traceTruncBetween h pos hN 0 (e t) (traceTruncForm hN f a) *
    (e (G b) + e (traceTruncForm hN f b) * δ (e t)) -
    traceTruncBetween h pos hN 0 (e t) (traceTruncForm hN f b) * s (G a)
  exact hx

end Q484.Crystal

