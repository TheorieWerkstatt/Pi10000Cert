import json
from pathlib import Path
j=json.loads(Path('/mnt/data/machin_reference_values.json').read_text())
out=['import MachinBlocks','import Data','import ScaleBinary','','namespace Pi10000Cert','','set_option maxRecDepth 16384','set_option maxHeartbeats 0','','private def blockScale : ℕ := (certS * 10 ^ 10) * 10 ^ 10','']
for x,blocks in [(5,j['blocks5']),(239,j['blocks239'])]:
 for idx,b in enumerate(blocks):
  a,z=b['start'],b['end']
  out += [f'/-- Block {idx}: [{a},{z}), x={x}. -/',f'theorem block_{x}_{idx} : B_low {x} blockScale {a} {z} =',f'    {b["value"]} := by','  norm_num [B_low, machinPair, arctanTerm, blockScale, certS]','']
 out += [f'/-- Sum of certified blocks for x={x}. -/',f'theorem lower_{x}_cert :',f'    arctanLowerScaled {x} blockScale {3580 if x==5 else 1060} =',f'    {j["values"]["L5" if x==5 else "L239"]} := by',f'  rw [lowerScaled_eq_block]','  -- The finite sum is split into the certified intervals.','  norm_num [B_low, machinPair, arctanTerm, blockScale, certS]','']
out += ['end Pi10000Cert','']
Path('/mnt/data/MachinBlockCerts.lean').write_text('\n'.join(out))
print('generated',len(out),'lines',Path('/mnt/data/MachinBlockCerts.lean').stat().st_size,'bytes')
