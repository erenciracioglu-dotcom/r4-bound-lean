module

public import FourTermBound.DVXPartner
public import FourTermBound.DVXLongPath
public import FourTermBound.DVXLongMode

@[expose] public section

/-!
# The factor of one row on a piece

Written by Claude (step C4 for `SampleContacts`; DS section 2, the step "DD
applies ... This yields DH (3) on the homogeneous coefficients"). For one
vertical mode of a test along an orbit on the parameter variables: if the
function along a sample has a noticeable mean against the mode on a slice, one
partner of the fixed list has, on a piece of a plan and for one fixed value of
the actual variables, a factor in the sense of DH on the box of the long
variables of the piece.
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

variable {f l p : ℕ} {L B : ℝ} {S₀ : DK.Frame k}
    {G : Law d k} {W : Law f k}

open Signal.Selection
variable {K₀ : Vec d →ₗ[ℝ] Vec d} {T : Vec f →ₗ[ℝ] Vec d} {M₀ : DK.Frame f}
  {P : DI.Sample.Path n J.n} {g₀ : Orbit J.n d k} {H₀ : AddSubgroup (Vec k)}

open DK
variable {R : System d f}

open Offers DG

/-- One row `u` of a test has a factor against a term along the path `P` on
the box `J`, with the partner frequency chosen. -/
def RowFactor (b : ℝ) (F : Test d k) (u : Pt k) (H₁ : DG.Term n) (J : Box)
    (P : DI.Sample.Path n J.n) (g : Orbit J.n d k) : Prop :=
  ∃ v : Pt 1, smallRow v (exp (10*b^290)) ∧
    Nonempty ((ScalarPartner.character H₁.F.G v H₁.g).Factor u F.G J
      (Pairs.rowLevel b) P g)

/-- From a noticeable probe average of a term against a vertical mode on a
box of any dimension at most `b^290` with long sides: a factor for that row.
This is the second half of `Covers.matchRow` followed by the mode factor. -/
theorem term_factor_long (hb : 100 ≤ b) (hJ : (J.n:ℝ) ≤ b^290)
    (hhalf : ∀ j, N ≤ 2*J.H j) (hl : b^200000 ≤ log N)
    (F : Test d k) (u : Pt k) (T₁ : Vec d → ℂ) (g : Orbit J.n d k)
    (H₁ : DG.Term n) (P : DI.Sample.Path n J.n)
    (hf : Data F b) (ht : DJ.Mode F (b^2) u T₁) (hh : Data H₁.F (b^289))
    (he : exp (-(2*b^289)) ≤ ‖probeAverage J H₁.value P (DJ.modeValue g u T₁)‖) :
    RowFactor b F u H₁ J P g := by
  have hcap : ∀ y, ‖DJ.modeValue g u T₁ y‖ ≤ 1 := fun y => by
    rw [DJ.modeValue,norm_mul,wave.norm,mul_one]
    exact ht.cap _
  obtain ⟨v,hv,hv'⟩ := H₁.obtain_row (Fejer.central hb hh) hcap (exp_pos _).le
    ((second_room hb).trans_le he)
  exact ⟨v,(Fejer.central hb hh).height v hv,
    DD.mode_factor_long hb hJ hhalf hl F u T₁ g H₁ v _ P hf ht hh
      ((Fejer.central hb hh).modes v hv) ((Fejer.central hb hh).height v hv) hv'⟩

end DH

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DX
open DN DN.LiftLaw DP DT Cubes Cubes.Count

variable {p d C : ℕ} {w t δ b : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

section chart
variable {A : Chart p w U}

/-- A vertical mode along the long orbit is the mode along the orbit, read at
the points of the long part. -/
lemma modeValue_longOrbit {d' k' : ℕ} (g : Orbit (A.longs + A.actual) d' k')
    (W : Progressions A.longs) (w₀ : Pt A.actual) (u : Pt k') (T₁ : Vec d' → ℂ) :
    DJ.modeValue (longOrbit g W w₀) u T₁ =
      fun y => DJ.modeValue g u T₁ (Fin.append (W.point y) w₀) := by
  funext y
  unfold DJ.modeValue
  rfl

/-- On a progression in the parameter variables: a noticeable mean of a term
along a sample against a vertical mode gives, for one fixed actual part, a
factor for that row on the box of the long part. -/
theorem piece_factor {b₂ : ℝ} {N d' k' : ℕ} (R : Spatial A)
    (V : Progressions (A.longs + A.actual)) (H₁ : DG.Term I.n)
    (F : Test d' k') (u : Pt k') (T₁ : Vec d' → ℂ)
    (g : Orbit (A.longs + A.actual) d' k')
    (hb : 100 ≤ b₂) (hJ : (A.longs:ℝ) ≤ b₂^290)
    (hhalf : ∀ j, N ≤ 2 * (Groups.head V).len j) (hl : b₂^200000 ≤ log N)
    (hf : Data F b₂) (ht : DJ.Mode F (b₂^2) u T₁) (hh : Data H₁.F (b₂^289))
    (he : exp (-(2*b₂^289)) ≤
      ‖cavg V.support (fun z => H₁.value (R.site z) * DJ.modeValue g u T₁ z)‖) :
    ∃ w₀ ∈ (Groups.tail V).support,
      DH.RowFactor b₂ F u H₁ (Groups.head V).box
        (longPath R (Groups.head V) w₀) (longOrbit g (Groups.head V) w₀) := by
  obtain ⟨w₀,hw,hle⟩ := long_restrict R V H₁ (DJ.modeValue g u T₁)
  refine ⟨w₀,hw,DH.term_factor_long (J := (Groups.head V).box) hb hJ hhalf hl F u T₁
    (longOrbit g (Groups.head V) w₀) H₁ (longPath R (Groups.head V) w₀) hf ht hh ?_⟩
  rw [modeValue_longOrbit]
  exact he.trans hle

/-- The conclusion of `partner_piece`, for a rule on the samples of a chart. -/
def PiecePartners (Q₀ : Rule (Drawn A)) (b : ℝ) (g₁ : Pt I.n → ℂ) : Prop :=
  ∃ (n : ℕ) (k : Fin n → ℕ) (F : ∀ i, Test (k i) 1) (o : ∀ i, Orbit I.n (k i) 1)
    (q : Fin n → ℕ) (u : Drawn A → ℝ),
    (n:ℝ) ≤ exp (b^10000) ∧
    (∀ i, Data (F i) (4*(b^49)^185) ∧ 0 < q i ∧ (q i:ℝ) ≤ exp (b^10000)) ∧
    (∀ R ∈ Q₀.nodes, 0 ≤ u R) ∧
    Q₀.apply u ≤ exp (-(b^2)) ∧
    ∀ R ∈ Q₀.nodes,
    ∀ V, DI.Slice b A.box V →
    ∀ χ, BillTest A.total b χ →
      u R < ‖cavg V.support (fun z => g₁ (R.R.site z) * χ z)‖ →
      ∃ i, ∀ (M : ℕ) (Q : Parts.Plan V (q i) M),
        (A.total:ℝ)/M + exp (b^10000) * (16 * A.total / M) <
          (‖cavg V.support (fun z => g₁ (R.R.site z) * χ z)‖ - u R) / exp (b^10000) →
        ∃ x ∈ Q.starts,
          (‖cavg V.support (fun z => g₁ (R.R.site z) * χ z)‖ - u R) / exp (b^10000) -
              (A.total:ℝ)/M -
              exp (b^10000) * (16 * A.total / M) ≤
            ‖cavg (Q.piece x).support
              (fun z => (((o i).test (F i) (R.R.site z) : ℝ) : ℂ) * χ z)‖

/-- DS section 2 for one row, for a rule on the samples of a chart. There are
a counted list of terms on the sites, each with a modulus, and one nonnegative
function `u₀` with small mean, such that for every sample, every slice and
every vertical mode of a test along an orbit on the parameter variables whose
mean against the given function along the sample exceeds `u₀`: one term of
the list has, for every plan with its modulus whose mesh is fine enough, on
one piece and for one fixed value of the actual variables, a factor for that
row on the box of the long variables of the piece, at any budget `b₂` that
dominates the data and for which the long sides of the piece are long. -/
def RowFactors (Q₀ : Rule (Drawn A)) (b : ℝ) (g₁ : Pt I.n → ℂ) : Prop :=
  ∃ (n : ℕ) (H : Fin n → DG.Term I.n) (q : Fin n → ℕ) (u₀ : Drawn A → ℝ),
    (n:ℝ) ≤ exp (b^10000) ∧
    (∀ i, Data (H i).F (4*(b^49)^185) ∧ 0 < q i ∧ (q i:ℝ) ≤ exp (b^10000)) ∧
    (∀ R ∈ Q₀.nodes, 0 ≤ u₀ R) ∧
    Q₀.apply u₀ ≤ exp (-(b^2)) ∧
    ∀ R ∈ Q₀.nodes,
    ∀ V : Progressions (A.longs + A.actual), DI.Slice b A.box V →
    ∀ (d' k' : ℕ) (F : Test d' k') (u : Pt k') (T₁ : Vec d' → ℂ)
      (g : Orbit (A.longs + A.actual) d' k'),
      BillTest A.total b (DJ.modeValue g u T₁) →
      u₀ R < ‖cavg V.support (fun z => g₁ (R.R.site z) * DJ.modeValue g u T₁ z)‖ →
      ∃ i, ∀ (M : ℕ) (Q : Parts.Plan V (q i) M) (b₂ : ℝ) (N : ℕ),
        (A.total:ℝ)/M + exp (b^10000) * (16 * A.total / M) <
          (‖cavg V.support (fun z => g₁ (R.R.site z) * DJ.modeValue g u T₁ z)‖ - u₀ R) /
            exp (b^10000) →
        100 ≤ b₂ → (A.longs:ℝ) ≤ b₂^290 →
        (∀ x j, N ≤ 2 * (Groups.head (Q.piece x)).len j) → b₂^200000 ≤ log N →
        Data F b₂ → DJ.Mode F (b₂^2) u T₁ → 4*(b^49)^185 ≤ b₂^289 →
        exp (-(2*b₂^289)) ≤
          (‖cavg V.support (fun z => g₁ (R.R.site z) * DJ.modeValue g u T₁ z)‖ - u₀ R) /
              exp (b^10000) -
            (A.total:ℝ)/M -
            exp (b^10000) * (16 * A.total / M) →
        ∃ x ∈ Q.starts, ∃ w₀ ∈ (Groups.tail (Q.piece x)).support,
          DH.RowFactor b₂ F u (H i) (Groups.head (Q.piece x)).box
            (longPath R.R (Groups.head (Q.piece x)) w₀)
            (longOrbit g (Groups.head (Q.piece x)) w₀)

theorem row_factor_chart {Q₀ : Rule (Drawn A)} {g₁ : Pt I.n → ℂ}
    (h : PiecePartners Q₀ b g₁) : RowFactors Q₀ b g₁ := by
  obtain ⟨n,k,F₀,o,q,u₀,hn,hdat,hu0,hu,hs⟩ := h
  refine ⟨n,fun i => ⟨k i,F₀ i,o i⟩,q,u₀,hn,hdat,hu0,hu,?_⟩
  intro R hR V hV d' k' F u T₁ g hχ hpos
  obtain ⟨i,hi⟩ := hs R hR V hV _ hχ hpos
  refine ⟨i,fun M Q b₂ N hloss hb2 hJ hhalf hl hF hT hdata hbig => ?_⟩
  obtain ⟨x,hx,hfin⟩ := hi M Q hloss
  exact ⟨x,hx,piece_factor R.R (Q.piece x) ⟨k i,F₀ i,o i⟩ F u T₁ g hb2 hJ
    (hhalf x) hl hF hT ((hdat i).1.increase hdata) (hbig.trans hfin)⟩

end chart

section atlas
variable (S : Atlas p w U) (call : Call p C δ w t I f U) (y : Center U)

/-- DS section 2 for one row, for the actual sampling rule: `RowFactors` holds
for the rule of the samples at any model budget `b` above `budget p w` with
`b^10000 ≤ E p`. -/
theorem row_factor (hb : budget p w ≤ b) (hE : b^10000 ≤ E p)
    (g₁ : Pt I.n → ℂ) (hg : ∀ x ∈ I.sites, ‖g₁ x‖ ≤ 1) :
    RowFactors (A := (S.actualDensities call).atlas y) (S.draw call y) b g₁ :=
  row_factor_chart (partner_piece S call y hb hE g₁ hg)

end atlas

end DX

end FourTerm
