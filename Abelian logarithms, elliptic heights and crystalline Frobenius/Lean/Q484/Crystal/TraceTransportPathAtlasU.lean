import Q484.Crystal.TraceTransportULift
import Q484.Crystal.TraceTransportPairAtlas
import Q484.Crystal.TraceTransportRebase

namespace Q484.Crystal
open Polynomial WeierstrassCurve
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {I : Ideal A} {N : ℕ} {J : Type*}
local notation "T" => AdjoinRoot (X^N : A[X])
local notation "ι" => algebraMap A T
local notation "S" => AdjoinRoot.root (X^N : A[X])

set_option maxHeartbeats 1500000 in
theorem trace_transport_path_atlas_u (W : WeierstrassCurve.Affine R)
    (h : DividedPowers I) (pos : 0 < N) (hN : (N : A) = 0)
    (x y a b : J → A) (hx : ∀ i j, x i-x j ∈ I) (hy : ∀ i j, y i-y j ∈ I)
    (base : ∀ i, (W.map (algebraMap R A)).Equation (x i) (y i))
    (bez : ∀ i, let V := W.map (algebraMap R A)
      a i*(V.a₁*y i-(3*(x i)^2+2*V.a₂*x i+V.a₄))+b i*(2*y i+V.a₁*x i+V.a₃) = 1) :
    ∃ P : TracePathAtlas R A W.CoordinateRing I N J,
      (∀ i, P.f i (AdjoinRoot.of W.polynomial X) = x i) ∧
      (∀ i, P.f i (AdjoinRoot.root W.polynomial) = y i) ∧
      (∀ i j, P.ev i j S = b i*(x j-x i)-a i*(y j-y i)) ∧
      ∀ i, ∃ p : T × T, p.1 ∈ Ideal.span {S} ∧ p.2 ∈ Ideal.span {S} ∧
        P.path i (AdjoinRoot.of W.polynomial X) = ι (x i)+p.1 ∧
        P.path i (AdjoinRoot.root W.polynomial) = ι (y i)+p.2 ∧
        ((W.map (algebraMap R A)).map ι).Equation (ι (x i)+p.1) (ι (y i)+p.2) ∧
        ι (b i)*p.1-ι (a i)*p.2 = S := by
  let V := W.map (algebraMap R A)
  have ht : (N : T) = 0 := by simpa only [map_natCast,map_zero] using congrArg ι hN
  choose p hp using fun i => (trace_transport_trunc_plane N V (x i) (y i)
    (a i) (b i) (base i) (bez i)).exists
  choose f hf using fun i => trace_transport_u_lift W _ _ (base i)
  choose path hpath using fun i => trace_transport_u_lift W _ _
    (trace_transport_u_tower (A := A) W _ _ (hp i).2.2.1)
  have hz (i : J) (z : W.CoordinateRing) :
      traceTruncEval N (0 : A) (zero_pow pos.ne') (path i z) = f i z := by
    let e := traceTruncEval N (0 : A) (zero_pow pos.ne')
    have he : (e.restrictScalars R).comp (path i) = f i := by
      apply trace_transport_u_ext W
      · change e (path i (AdjoinRoot.of W.polynomial X)) = f i (AdjoinRoot.of W.polynomial X)
        simp only [e,(hpath i).1,(hf i).1,map_add,AlgHom.commutes,Algebra.algebraMap_self_apply,
          trace_trunc_eval_zero_of_mem N pos _ (hp i).1,add_zero]
      · change e (path i (AdjoinRoot.root W.polynomial)) = f i (AdjoinRoot.root W.polynomial)
        simp only [e,(hpath i).2,(hf i).2,map_add,AlgHom.commutes,Algebra.algebraMap_self_apply,
          trace_trunc_eval_zero_of_mem N pos _ (hp i).2.1,add_zero]
    exact DFunLike.congr_fun he z
  have hr := fun i j => trace_transport_rebase N h ht V (x i) (y i) (x j) (y j)
    (a j) (b j) (hx i j) (hy i j) (base j) (bez j) (p i) (p j)
    ⟨(hp i).1,(hp i).2.1,(hp i).2.2.1⟩ (hp j)
  have he (i j : J) (σ : T →ₐ[A] T)
      (ex : ι (x j)+σ (p j).1 = ι (x i)+(p i).1)
      (ey : ι (y j)+σ (p j).2 = ι (y i)+(p i).2) :
      (σ.restrictScalars R).comp (path j) = path i := by
    apply trace_transport_u_ext W
    · change σ (path j (AdjoinRoot.of W.polynomial X)) = path i (AdjoinRoot.of W.polynomial X)
      rw [(hpath j).1,(hpath i).1,map_add,AlgHom.commutes,ex]
    · change σ (path j (AdjoinRoot.root W.polynomial)) = path i (AdjoinRoot.root W.polynomial)
      rw [(hpath j).2,(hpath i).2,map_add,AlgHom.commutes,ey]
  obtain ⟨P,ef,ep,ev⟩ := tracePairAtlasWithEval pos x y a b hx hy p
    (fun i => ⟨(hp i).1,(hp i).2.1⟩) f path hz hr he
  refine ⟨P,?_,?_,ev,?_⟩
  · rw [ef]
    exact fun i => (hf i).1
  · rw [ef]
    exact fun i => (hf i).2
  · rw [ep]
    exact fun i => ⟨p i,(hp i).1,(hp i).2.1,(hpath i).1,(hpath i).2,(hp i).2.2⟩

end Q484.Crystal

