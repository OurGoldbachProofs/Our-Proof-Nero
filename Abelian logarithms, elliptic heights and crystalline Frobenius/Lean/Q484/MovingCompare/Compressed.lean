import Q484.MovingCompare.ChainLocal
namespace Q484.MovingCompare
open Q484.Upper Q484.Smooth Q484.Compression Q484.Quant

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K]

attribute [local instance] LocalInput.finJ LocalInput.decJ LocalInput.finX LocalInput.decX
  LocalInput.finY LocalInput.decY

variable {τ : K →ₐ[ℚ] ℂ} {g : K ≃ₐ[F] K} {s d : ℕ}
    {base : Entry s d → K} {model : Entry s d → ℂ} {precision : ℝ}

theorem LocalInput.compressed (v : LocalInput τ g base model precision) :
    let σ := (orbitEmbedding τ g).toRingHom
    let coeff := fun a => (v.terms a).map fun c => (σ c.1, c.2)
    let cost := fun l => ∑ j, v.r l j * ∏ k ∈ Finset.univ.erase j, Fintype.card (v.Y k)
    let main := fun a => station
      (fun l => Matrix.diagonal (fun y : ∀ j, v.Y j => ∏ j, v.f l j (y j))) (coeff a)
    ∃ left : Matrix (ChainEnd s d) (∀ j, v.Y j) ℂ,
    ∃ right : Matrix (∀ j, v.Y j) (ChainEnd s d) ℂ,
    ∃ correction : v.S → Matrix (∀ j, v.Y j) (∀ j, v.Y j) ℂ,
    (∀ e y, ‖left e y‖ ≤ (∏ j, (Fintype.card (v.X j) : ℝ)) * (v.R * ∏ j, v.Q j)) ∧
    (∀ y e, ‖right y e‖ ≤ (∏ j, (Fintype.card (v.X j) : ℝ)) * ((∏ j, v.I j) * v.R)) ∧
    (∀ a x y, ‖correction a x y‖ ≤
      (Fintype.card (∀ j, v.X j) : ℝ)^2 * (∏ j, v.I j) * v.R * (∏ j, v.Q j) + v.D) ∧
    (∀ a, (correction a).rank ≤ ((v.corr a).map σ).rank + (
      ((coeff a).map fun t => if t.2.isEmpty then
        Fintype.card (∀ j, v.Y j) - Fintype.card (∀ j, v.X j) else 0).sum +
      ((coeff a).map fun t => (t.2.map cost).sum).sum)) ∧
    model = orbitSlice (fun a => main a + correction a) v.word left right := by
  obtain @⟨J,L,S,finJ,decJ,X,Y,finX,decX,finY,decY,U,E,normE,loc,ideal,x,y,radius,hy,
    A,Lip,shift,terms,word,out,input,corr,b,δ,R,P,C,loss,hB,hd,hp,hc,hU,hL,hcLip,hI,hδ,hb,
    T,hT,hR,ho,hi,hs,hw,hcost,hprec,f,r,I,Q,D,actual,realization⟩ := v
  obtain ⟨sel,hm,eq⟩ := realization
  obtain ⟨left,right,corr',hl,hr,hz,hrk,heq⟩ := (changedFieldChain τ g U loc ideal x y hy A Lip shift terms word out input corr
    b δ R P C loss precision hB hd hp hc hU hL hcLip hI hδ hb T hT hR ho hi hs hw hcost
    hprec f r I Q D sel hm).2
  exact ⟨left,right,corr',hl,hr,hz,hrk,eq.trans heq⟩

end Q484.MovingCompare


