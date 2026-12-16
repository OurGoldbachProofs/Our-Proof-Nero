import Q484.TraceNext.WideScalar
import Q484.TraceNext.Install
import Q484.TraceNext.InstallScalar
import Q484.TraceNext.LocalFeeAtScale
import Q484.TraceNext.OrdinaryCore
import Q484.TraceNext.DimensionShape
import Q484.TraceNext.TilePadding

namespace Q484.TraceNext
open Q484.Scales Q484.Tensor Q484.Smooth Q484.Compression Q484.Readout Q484.General
open Q484.ExtensionsFull Q484.TraceFull Q484.Upper Real Filter Asymptotics
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 9500000
set_option maxRecDepth 8192
set_option quotPrecheck false

theorem installScale {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k b₀ r : ℕ} (hk : 0 < k) {a η E z : ℝ}
    (ha : 0 < a) (hη : 0 < η) (hz : 0 ≤ z) (hE : 2*(2*(z+1)+1) ≤ E)
    (β C c z₁ C₁ : ℝ) :
    ∀ᶠ i in atTop,
    let m := M i
    let R := smoothR m
    ∀ J : ℕ, 0 < J → J ≤ jetOrder m →
    let deg := ⌊D i⌋₊
    ∀ {σ Ξ X D₀ κ W : Type} [Fintype σ] [DecidableEq σ]
    {slots w d₀ N H : ℕ} {full : Finset σ} {q : Fin w → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D₀] [DecidableEq D₀]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ j, NeZero (N * q j)] (u : BoxInputs Ξ X D₀ κ W slots m J d₀ N full q)
    (Q Pwide initial x y z' : ℝ),
    let B := (2:ℝ)^(Q*R^E)
    let δ := B*(x+y)+z'
    let m₁ := b₀*full.card
    let s := gridS k m
    let N₁ := N
    ∀ (sample : SliceArray H m₁ N₁ s ℂ)
    (Z : Ξ → Matrix X X ℂ) (terms : Fin (m₁*s) × Bool → List (ℂ × List Ξ))
    (corr : Fin (m₁*s) × Bool → Matrix X X ℂ)
    (out : Matrix (sliceEndpoint H m₁ N₁ s) X ℂ) (input : Matrix X (sliceEndpoint H m₁ N₁ s) ℂ)
    (read : sample = sliceMatrix (fun t => station Z (terms t) + corr t) word out input)
    (err : ℕ) (P : ℝ)
    (hX : (Fintype.card X : ℝ) ≤ B)
    (ht : ∀ t, ((terms t).length : ℝ) ≤ 3 * R)
    (hlen : ∀ t, ∀ w ∈ terms t, w.2.length ≤ r)
    (hw : ∀ t, ∀ w ∈ terms t, ‖w.1‖ ≤ B)
    (hc : ∀ t x y, ‖corr t x y‖ ≤ B)
    (ho : ∀ x y, ‖out x y‖ ≤ B) (hi : ∀ x y, ‖input x y‖ ≤ B)
    (hZ : ∀ l x y, ‖Z l x y‖ ≤ B-δ)
    (U : Fin k → ℕ) (V : ↥full → Fin w → ℕ) (v : Fin w → Fin b₀ → ℤ)
    (hU : ∀ l s j p g, (u.x l s j p g).natAbs ≤ ∏ t, U t)
    (hV : ∀ p g j t, (u.Δ p g j t).natAbs ≤ V j t)
    (hN : N = m^k) (hq : q = sideMultiplier (fun j => ‖v j‖) deg (2*a*k) η)
    (hv : ∀ j, v j ≠ 0) (hd₀ : 0 < d₀)
    (budget : (deg:ℝ)^(η + 2*a*k*(w:ℝ)) * (∏ j, ‖v j‖) ≤ (d₀:ℝ))
    (hu : ∀ t, (U t:ℝ) ≤ (m:ℝ)*(deg:ℝ)^(2*a)*R^C)
    (hb : (Fintype.card κ:ℝ) ≤ R^c) (hwidth : ∀ j t, (V j t:ℝ) ≤ ‖v t‖)
    (hsize : ((2*⌈2*R⌉₊^3*full.card*(1+w) : ℕ):ℝ) ≤ R^16)
    (herr : (err:ℝ)*(2*R)^3 ≤ Fintype.card X)
    (hH : 0 < H) (hw₀ : 0 < w) (hw₁ : w ≤ b₀)
    (hcoset : Fintype.card D₀ * N^w * d₀ = N^b₀)
    (hcore : Fintype.card (JetIndex (fullᶜ).card J × (W × (Fin slots → Fin N))) = H)
    (hn : 1 ≤ (full.card:ℝ)) (haux : b₀*full.card ≤ auxU k m)
    (hlg : log (H:ℝ) ≤ (full.card:ℝ) * (β * log R))
    (hdim : Fintype.card X = H*N^m₁)
    (hQ : (m:ℝ) ≤ Q) (hQ' : Q ≤ (m:ℝ)*(D i)^(2*a)) (hwide : Pwide = (m:ℝ)*(D i)^(4*a))
    (hP : 0 ≤ P) (hP' : P ≤ (2:ℝ)^(R^z₁))
    (hprod : ((∏ t, U t : ℕ):ℝ) ≤ (2:ℝ)^((m:ℝ)*R^C₁))
    (hD : (Fintype.card D₀ : ℝ) ≤ (2:ℝ)^(R^(2*z)))
    (hκ : (Fintype.card κ : ℝ) ≤ (2:ℝ)^(R^(2*z)))
    (hg : ((fullᶜ).card:ℝ) ≤ (2:ℝ)^(R^(2*z)))
    (hf : (full.card:ℝ) ≤ (2*R)^z)
    (hleft : ∀ ξ L, u.letter ξ = .inl L → ∀ i j, ‖L i j‖ ≤ (2:ℝ)^(Pwide * R^(2*z)))
    (hp : ∀ p g j, j ∈ fullᶜ → ‖u.proper p g j‖ ≤ P)
    (hs : ∀ p g x, (u.scalar p g x).re = 0)
    (hX₀ : (Fintype.card X:ℝ) ≤ 2^((m:ℝ)*(2*R)^z))
    (hpoly : (m:ℝ)*(2*R)^z ≤ ((m^3:ℕ):ℝ))
    (hL : u.L₀ ≤ 2^(m^4)) (he : (2:ℝ)^(-(m:ℝ)^4)/3 ≤ u.ε)
    (ha₁ : u.a₁ ≤ 2^(m^4)) (hb₁ : u.b₁ ≤ 2^(m^4))
    (split : ∀ l, ∃ L E : Matrix X X ℂ, Z l = u.U₀ l + L + E ∧ L.rank ≤ err ∧
      (∀ a c, ‖u.U₀ l a c‖ ≤ (2:ℝ)^(Pwide*(2*R)^(2*(z+1)+1))) ∧ ∀ a c, ‖E a c‖ ≤ δ)
    (hcorr : ∀ t, ((corr t).rank : ℝ) ≤ initial * Fintype.card X),
    Node b₀ k r m deg η β E Q (stationWeight R initial) x y z' sample := by
  have h := floor_scale hm hd hr hl
  filter_upwards [wideScalar hm hd hr hl ha hz hE, localFeeUniform h k b₀ hη C c,
    gridPadding h hk hη b₀ β, ordinaryCore h (4*a) (2*z) z₁ C₁ β r,
    hm.eventually (eventually_ge_atTop 4), (smooth_top.comp hm).eventually
      (eventually_ge_atTop 2)] with i scalar fees pad core hm₀ hR
  intro m R J hj0 hjet deg σ Ξ X D₀ κ W _ _ slots w d₀ N H full q _ _ _ _ _ _ _ _ _ _ u Q Pwide initial
    x y z' B δ m₁ s N₁ sample Z terms corr out input read err P hX ht hlen hw hc ho hi hZ
    U V v hU hV hN hq hv hd₀ budget hu hb hwidth hsize herr hH hw₀ hw₁ hcoset hcore hn
    haux hlg hdim hQ hQ' hwide hP hP' hprod hD hκ hg hf hleft hp hs hX₀ hpoly hL he ha₁ hb₁ split hcorr
  have hR' : 2 ≤ R := hR
  obtain ⟨hwide',hb',hB,hR₀,hY,hf'⟩ := scalar Q Pwide hQ hQ' hwide
  obtain ⟨fee,hcost,hfee⟩ := fees w hw₀ hw₁ u U V v (2*a) ⌈2*R⌉₊ err hU hV hN hq hv
    hd₀ (by positivity) budget hu hb hwidth hR' (le_trans (by linarith) (Nat.le_ceil (2*R))) hsize herr
  have shape := local_grid_shape (slots := slots) (D := D₀) (W := W) (J := J) (k := k) (level := m)
    (deg := deg) (η := η) (t := 2*a*k) (β := β) full q v hN hH hw₀ hw₁ hv
    (by positivity) hd₀ budget hq hcoset hcore hn haux hlg
  obtain ⟨hcard,hextra⟩ := pad (JetIndex (fullᶜ).card J × (W × (Fin slots → Fin N)))
    ((↥full → AddChar (faceBox (fun j => N * q j)) ℂ) × (↥full → D₀))
    (↥full → Fin (tileRows d₀ (∏ j, q j))) X H m₁ N s shape hdim
  have hf₂ : (2*R)^z ≤ R^(2*z) := by
    rw [Real.rpow_mul (by linarith : 0 ≤ R), Real.rpow_two]
    exact Real.rpow_le_rpow (by linarith) (by nlinarith) hz
  obtain ⟨hl',hr',hd',hy⟩ := core J hj0 hjet u (∏ t, U t) P Pwide hwide' hP hP' hprod hD hκ hg
    (hf.trans hf₂) (by rw [hcore]; exact hlg) hleft
  have hx : 0 < Fintype.card X := by rw [hdim]; exact Nat.mul_pos hH (pow_pos (NeZero.pos _) _)
  refine install u sample Z terms corr out input read err fee (∏ t, U t) P hX ht hlen hw hc ho hi hZ
    ?_ hm₀ (Nat.cast_le.mp (hf.trans hf')) hx (2*R) z hX₀ hpoly hL he ha₁ hb₁ hcost
    hP hb' hB hR₀ hU hp hs hl' hr' hd' hy hextra hfee hcard hcorr shape
  intro l
  obtain ⟨L,T,h₁,h₂,h₃,h₄⟩ := split l
  exact ⟨L,T,h₁,h₂,fun j k => (h₃ j k).trans hY,h₄⟩

#print axioms installScale
end Q484.TraceNext
