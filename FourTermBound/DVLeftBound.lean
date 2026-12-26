module

public import FourTermBound.DVLeftMetric

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local
variable {d k : ℕ} {F : Test d k} {x R r : ℝ}


lemma right_adjust (G : Law d k) (g v : Vec d × Vec k) (hg : Bounded g.1 R) :
    ∃ (b : Pt d) (c : Pt k),
      let u := G.prod v (asReal b,asReal c)
      Bounded u.1 (1+R) ∧ Bounded (G.prod g u).1 1 ∧ Bounded (G.prod g u).2 1 := by
  obtain ⟨b,hb⟩ := floor_reduce (G.prod g v).1
  obtain ⟨c,hc⟩ := floor_reduce ((G.prod g v).2 + G.cross (G.prod g v).1 (asReal b))
  refine ⟨b,c,?_,?_,?_⟩
  · intro i
    have he := abs_le.mp (hb i)
    simp only [Law.prod,Pi.add_apply] at he ⊢
    rw [abs_le]
    constructor <;> linarith only [he,abs_le.mp (hg i)]
  · rw [← Law.assoc]
    exact hb
  rw [← Law.assoc]
  change Bounded ((G.prod g v).2+asReal c+G.cross (G.prod g v).1 (asReal b)) _
  rw [add_right_comm]
  exact hc

def leftPrice (x R : ℝ) := exp x * (1+x^2*exp x*(1+R))

/-- DH §5, uniform in the common factor on the right. It is enough
to bound the horizontal size of the first of the two left factors. -/
theorem Data.left (hf : Data F x) (g g' v : Vec d × Vec k) (hR : 0 ≤ R)
    (hg : Bounded g.1 R) (hr : 0 ≤ r) (hu : Bounded (g.1-g'.1) r)
    (hz : Bounded (g.2-g'.2) r) :
    |F.read (F.G.prod g v)-F.read (F.G.prod g' v)| ≤ leftPrice x R * r := by
  obtain ⟨b,c,hb,h₁,h₂⟩ := right_adjust F.G g v hg
  let u := F.G.prod v (asReal b,asReal c)
  let D := x^2 * exp x * (1+R)
  have hm : 0 ≤ D := by unfold D; positivity
  rw [← F.read_inv (F.G.prod g v) b c,← F.read_inv (F.G.prod g' v) b c,
    Law.assoc,Law.assoc,leftPrice,mul_assoc]
  apply hf.near_unit h₁ h₂ (by positivity)
  · change Bounded ((g.1+u.1)-(g'.1+u.1)) ((1+D)*r)
    rw [add_sub_add_right_eq_sub,add_mul,one_mul]
    exact fun i => (hu i).trans (le_add_of_nonneg_right (mul_nonneg hm hr))
  change Bounded ((g.2+u.2+F.G.cross g.1 u.1) - (g'.2+u.2+F.G.cross g'.1 u.1)) ((1+D)*r)
  rw [add_sub_add_comm,add_sub_add_right_eq_sub,add_mul,one_mul]
  intro j
  exact (abs_add_le _ _).trans (add_le_add (hz j) (hf.cross_pair hr (by positivity) hu hb j))

end FourTerm
