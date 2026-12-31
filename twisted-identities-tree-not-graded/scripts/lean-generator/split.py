# Split the generated Hultman.lean into lean/HultA.lean (table + normal-form lemmas) and lean/HultB.lean.
s = open('Hultman.lean').read()
i = s.index("\ntheorem cl (k : ℕ)")
hdr = """import HultA

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Hult
open CoxeterSystem
local notation "π" => cs.wordProd
local notation "ℓ" => cs.length
"""
open('HultA.lean', 'w').write(s[:i] + "\nend Hult\n")
open('HultB.lean', 'w').write(hdr + s[i:])
