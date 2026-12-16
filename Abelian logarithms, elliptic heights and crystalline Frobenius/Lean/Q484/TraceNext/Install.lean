import Q484.TraceNext.Node
import Q484.TraceNext.LocalChain
import Q484.TraceNext.RankUniform
import Q484.TraceNext.EnvelopeBasis
namespace Q484.TraceNext
open Q484.Scales Q484.Tensor Q484.Smooth Q484.Compression Q484.Readout Q484.General Q484.ExtensionsFull
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ}
    {q : Fin n₀ → ℕ} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : BoxInputs Ξ X D κ W k m J d₀ N full q)

local notation "Core₀" => (JetIndex (fullᶜ).card J × (W × (Fin k → Fin N)))
local notation "A₀" => ((↥full → AddChar (faceBox (fun i => N * q i)) ℂ) × (↥full → D))
local notation "Rep₀" => (↥full → Fin (tileRows d₀ (∏ i, q i)))
local notation "State₀" => ((Core₀ × A₀) × Rep₀)

theorem install {H m₁ N₁ s r b₀ k₀ : ℕ} {deg η β E Q initial x y z : ℝ}
    (sample : SliceArray H m₁ N₁ s ℂ) :
    let R := smoothR m
    let B := (2:ℝ)^(Q*R^E)
    let Y := (2:ℝ)^(m^10)
    let δ := B*(x+y)+z
    let b := (2:ℝ)^(m^8)
    ∀ (Z : Ξ → Matrix X X ℂ) (terms : Fin (m₁*s) × Bool → List (ℂ × List Ξ))
    (corr : Fin (m₁*s) × Bool → Matrix X X ℂ)
    (out : Matrix (sliceEndpoint H m₁ N₁ s) X ℂ) (input : Matrix X (sliceEndpoint H m₁ N₁ s) ℂ)
    (read : sample = sliceMatrix (fun t => station Z (terms t) + corr t) word out input)
    (err fee n : ℕ) (P : ℝ)
    (hX : (Fintype.card X : ℝ) ≤ B)
    (ht : ∀ t, ((terms t).length : ℝ) ≤ 3 * R)
    (hlen : ∀ t, ∀ w ∈ terms t, w.2.length ≤ r)
    (hw : ∀ t, ∀ w ∈ terms t, ‖w.1‖ ≤ B)
    (hc : ∀ t x y, ‖corr t x y‖ ≤ B)
    (ho : ∀ x y, ‖out x y‖ ≤ B) (hi : ∀ x y, ‖input x y‖ ≤ B)
    (hZ : ∀ l x y, ‖Z l x y‖ ≤ B-δ)
    (split : ∀ l, ∃ L E : Matrix X X ℂ, Z l = u.U₀ l + L + E ∧ L.rank ≤ err ∧
      (∀ a c, ‖u.U₀ l a c‖ ≤ Y) ∧ ∀ a c, ‖E a c‖ ≤ δ)
    (hm : 4 ≤ m) (hf : full.card ≤ m) (hx : 0 < Fintype.card X)
    (R₀ z₀ : ℝ) (hX₀ : (Fintype.card X : ℝ) ≤ 2^((m:ℝ)*R₀^z₀))
    (hpoly : (m:ℝ)*R₀^z₀ ≤ ((m^3:ℕ):ℝ))
    (hL : u.L₀ ≤ 2^(m^4)) (he : (2:ℝ)^(-(m:ℝ)^4)/3 ≤ u.ε)
    (ha : u.a₁ ≤ 2^(m^4)) (hb₁ : u.b₁ ≤ 2^(m^4))
    (hcost : ∀ l, u.cost l ≤ fee)
    (hP : 0 ≤ P) (hb : 2 ≤ b) (hB : B ≤ b) (hR : 3 * R ≤ b)
    (hoff : ∀ ξ l i w a, (u.x ξ l i w a).natAbs ≤ n)
    (hp : ∀ w a i, i ∈ fullᶜ → ‖u.proper w a i‖ ≤ P)
    (hs : ∀ w a p, (u.scalar w a p).re = 0)
    (hleft : ∀ ξ L, u.letter ξ = .inl L → ∀ i j, ‖L i j‖ ≤ b)
    (hright : (Fintype.card ((↥full → D) × (W × (Fin k → Fin N))) : ℝ) *
      (max 1 ((fullᶜ).card * ((Fintype.card κ : ℝ) * ((n : ℝ) * P)))) ^ J ≤ b)
    (hd : (Fintype.card Core₀ : ℝ) ≤ b) (hy : b^(2*r+4) ≤ Y)
    (hextra : ((Fintype.card State₀ - Fintype.card X : ℕ):ℝ) * R^3 ≤ Fintype.card State₀)
    (hfee : ((err+fee:ℕ):ℝ) * R^3 ≤ Fintype.card State₀)
    (hcard : Fintype.card X ≤ Fintype.card State₀)
    (hcorr : ∀ t, ((corr t).rank : ℝ) ≤ initial * Fintype.card X)
    (shape : RealGridShape b₀ m deg k₀ H m₁ N₁ s
      (Fintype.card A₀) (Fintype.card Rep₀) (Fintype.card Core₀) η β),
    Node b₀ k₀ r m deg η β E Q (stationWeight R initial) x y z sample := by
  intro R B Y δ b Z terms corr out input read err fee n P hX ht hlen hw hc ho hi
    hZ split hm hf hx R₀ z₀ hX₀ hpoly hL he ha hb₁ hcost hP hb hB hR hoff hp hs
    hleft hright hd hy hextra hfee hcard hcorr shape
  have hbound := envelopeBasis u hm hf hx hX₀ hpoly hL he ha hb₁
  have hrank := (stationWeight_bounds (δ := initial) (smoothR_pos m)).2.2
  obtain ⟨data,hcore,hA,hI⟩ := localChain (U := auxU k₀ m) (weight := stationWeight R initial)
    u sample Z terms corr out input read err fee n P b hX ht hlen hw hc ho hi hZ split hbound
    hcost hP hb hB hR hoff hp hs hleft hright hd hy hextra hfee
    (fun t => (hrank _ _ (hcorr t)).trans (Nat.cast_le.mpr hcard))
  refine ⟨data,?_⟩
  letI := data.fa
  letI := data.fr
  letI := data.fh
  simpa only [← Nat.card_eq_fintype_card,hcore,hA,hI] using shape

#print axioms install
end Q484.TraceNext
