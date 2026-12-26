import numpy as np,sys
np.load(sys.argv[1])['mu'].astype(np.float64).tofile(sys.argv[2])
