module

public import FourTermBound.DVPackColumns

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Series
open DM Cubes.Count
variable {j n l m q L : ℕ} {a b h t N S R : ℝ}
variable {ν : Pos j → ℝ} {s t' : Finset (Col j)} {f g : Col j → ℂ}
variable {A D : ℝ} {M : ℕ}

variable {β : Type} (G : Blocks n m l)
variable (V : Progressions n)

def unitBlock (j : ℕ) (i : Fin m) := input V j (G.r i) (G.x i) (G.y i)

lemma pack_mem (Y : Table n j) :
    pack G Y ∈ Fintype.piFinset (fun i => (unitBlock G V j i).all) ↔ Y ∈ cubes j V := by
  simp only [Fintype.mem_piFinset,cubes,unitBlock,Block.all,input,pack,mem_product]
  constructor
  · intro h k
    rcases visits G k with ⟨i,rfl⟩|⟨i,k,rfl⟩|⟨i,k,rfl⟩
    · exact (h i).1
    · exact ((h i).2 k).1
    exact ((h i).2 k).2
  intro h i
  exact ⟨h _,fun _ => ⟨h _,h _⟩⟩

lemma pack_image (j : ℕ) : (cubes j V).image (pack G) =
    Fintype.piFinset (fun i => (unitBlock G V j i).all) := by
  ext z
  constructor
  · intro hz
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hz
    exact (pack_mem G V Y).mpr hY
  intro hz
  exact mem_image.mpr ⟨flatten G z,(pack_mem G V _).mp (by rwa [pack_flatten]),pack_flatten _ _⟩

lemma factor_tables (f : Fin m → Batch j l → ℂ) :
    cavg (cubes j V) (fun Y => ∏ i, f i (pack G Y i)) =
      ∏ i, cavg (unitBlock G V j i).all (f i) := by
  rw [← joint_pi,← pack_image]
  simp only [cavg,sum_image (pack_injective G).injOn,card_image_of_injective _ (pack_injective G)]

lemma reads (hz : G.offset = 0) (Y : Table n j) (i : Fin m) (s : Face j) :
    result (poly (pack G Y i)) s = G.products (Cubes.point (rows Y) s) i := by
  simp only [poly_read,pack,Blocks.products,hz,Pi.zero_apply,zero_add,face_eq]

end Series
end Cubes
end FourTerm
